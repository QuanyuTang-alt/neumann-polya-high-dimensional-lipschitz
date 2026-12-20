module

public import HighDimensionalNeumannPolya.WaveDerivativeDifference

/-!
Relative continuity in the Hilbert--Schmidt perturbation. The exact
remainder difference consists of a quadratic increment and a
two-factor first-variation difference, with no smallness requirement
on the operator norm of the perturbed generator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem waveLinearNormalized_add_perturbations (A E F : H →L[ℂ] H) (u : ℝ) :
    waveLinearNormalized A (E + F) u =
      waveLinearNormalized A E u + waveLinearNormalized A F u := by
  have hc (D : H →L[ℂ] H) : Continuous (fun r : ℝ =>
      (r : ℂ) • (operatorWave A ((1 - r) * u) * D * waveTaylorFirst A (r * u)) +
        ((1 - r : ℝ) : ℂ) • (waveTaylorFirst A ((1 - r) * u) * D)) :=
    (Complex.continuous_ofReal.smul
      ((((operatorWave_continuous A).comp
        ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
          ((waveTaylorFirst_continuous A).comp (continuous_id.mul continuous_const)))).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
        (((waveTaylorFirst_continuous A).comp
          ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const))
  unfold waveLinearNormalized
  rw [← intervalIntegral.integral_add (f := fun r : ℝ =>
      (r : ℂ) • (operatorWave A ((1 - r) * u) * E * waveTaylorFirst A (r * u)) +
        ((1 - r : ℝ) : ℂ) • (waveTaylorFirst A ((1 - r) * u) * E))
    (g := fun r : ℝ =>
      (r : ℂ) • (operatorWave A ((1 - r) * u) * F * waveTaylorFirst A (r * u)) +
        ((1 - r : ℝ) : ℂ) • (waveTaylorFirst A ((1 - r) * u) * F))
    ((hc E).intervalIntegrable 0 1) ((hc F).intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  simp only [mul_add, add_mul, smul_add]
  abel

theorem operatorFourierLinear_add_perturbations {w : ℝ → ℂ} (hw : Integrable w)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E F : H →L[ℂ] H) :
    operatorFourierLinear w A (E + F) =
      operatorFourierLinear w A E + operatorFourierLinear w A F := by
  unfold operatorFourierLinear
  simp_rw [waveLinearNormalized_add_perturbations, smul_add]
  exact integral_add (operatorFourierLinear_integrable hw hA E)
    (operatorFourierLinear_integrable hw hA F)

variable [SeparableSpace H]

theorem operatorFourierLinear_sub_generators_isTraceClass {w : ℝ → ℂ} (hw : Integrable w)
    {A B D : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) :
    IsTraceClass (operatorFourierLinear w B D - operatorFourierLinear w A D) := by
  rw [operatorFourierLinear_sub_generators hw hA hB hF hD]
  exact (weightedWaveDerivativeDifference w A B D hF hD).traceClass

theorem operatorFourierLinear_sub_generators_traceNorm_le {w : ℝ → ℂ} (hw : Integrable w)
    {A B D : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) :
    traceNorm (operatorFourierLinear w B D - operatorFourierLinear w A D) ≤
      (∫ u, ‖w u‖) * hilbertSchmidtNorm (B - A) * hilbertSchmidtNorm D := by
  rw [operatorFourierLinear_sub_generators hw hA hB hF hD]
  exact weightedWaveDerivativeDifference_norm_le hw hA hB hF hD

theorem weightedWaveRemainder_sub_perturbations {w : ℝ → ℂ} (hw : Integrable w)
    {A E E' : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E)
    (hSAE' : IsSelfAdjoint E') (hE : IsHilbertSchmidt E) (hE' : IsHilbertSchmidt E') :
    weightedWaveRemainder w A E' hE' - weightedWaveRemainder w A E hE =
      weightedWaveRemainder w (A + E) (E' - E) (hE'.sub hE) +
        weightedWaveDerivativeDifference w A (A + E) (E' - E)
          (by simpa only [add_sub_cancel_left] using hE) (hE'.sub hE) := by
  apply TraceOperator.ext
  simp only [TraceOperator.operator_sub, TraceOperator.operator_add]
  rw [← operatorFourierTest_remainder hw hA hSAE' hE',
    ← operatorFourierTest_remainder hw hA hSAE hE,
    ← operatorFourierTest_remainder hw (hA.add hSAE) (hSAE'.sub hSAE) (hE'.sub hE),
    ← operatorFourierLinear_sub_generators hw hA (hA.add hSAE)]
  have hsum : A + E + (E' - E) = A + E' := by abel
  have hadd := operatorFourierLinear_add_perturbations hw hA E (E' - E)
  rw [add_sub_cancel] at hadd
  rw [hsum, hadd]
  abel

theorem weightedWaveRemainder_sub_perturbations_norm_le {w : ℝ → ℂ} (hw : Integrable w)
    {A E E' : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E)
    (hSAE' : IsSelfAdjoint E') (hE : IsHilbertSchmidt E) (hE' : IsHilbertSchmidt E') :
    ‖weightedWaveRemainder w A E' hE' - weightedWaveRemainder w A E hE‖ ≤
      (∫ u, ‖w u‖) * (hilbertSchmidtNorm E * hilbertSchmidtNorm (E' - E) +
        hilbertSchmidtNorm (E' - E) ^ 2 / 2) := by
  rw [weightedWaveRemainder_sub_perturbations hw hA hSAE hSAE' hE hE']
  apply (norm_add_le _ _).trans
  apply (add_le_add
    (weightedWaveRemainder_norm_le hw (hA.add hSAE) (hSAE'.sub hSAE) (hE'.sub hE))
    (weightedWaveDerivativeDifference_norm_le hw hA (hA.add hSAE)
      (by simpa only [add_sub_cancel_left] using hE) (hE'.sub hE))).trans_eq
  rw [add_sub_cancel_left, hilbertSchmidtNorm_sq]
  ring

end HighDimensionalNeumannPolya
