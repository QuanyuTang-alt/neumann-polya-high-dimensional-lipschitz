module

public import HighDimensionalNeumannPolya.WaveTaylor

/-!
Integrable Fourier superpositions of the nonsingular operator Taylor
quotients. The second-order difference equals the actual nuclear
twice-Duhamel integral, with an explicit L¹-weight bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def operatorFourierTest (w : ℝ → ℂ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  ∫ u, w u • waveTaylorSecond A u

def operatorFourierLinear (w : ℝ → ℂ) (A E : H →L[ℂ] H) : H →L[ℂ] H :=
  ∫ u, w u • waveLinearNormalized A E u

theorem operatorFourierTest_integrable {w : ℝ → ℂ} (hw : Integrable w)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    Integrable (fun u => w u • waveTaylorSecond A u) := by
  apply (hw.norm.mul_const (‖A‖ ^ 2 / 2)).mono'
  · exact hw.aestronglyMeasurable.smul (waveTaylorSecond_continuous A).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun u => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (waveTaylorSecond_norm_le hA u) (norm_nonneg _)

theorem operatorFourierLinear_integrable {w : ℝ → ℂ} (hw : Integrable w)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E : H →L[ℂ] H) :
    Integrable (fun u => w u • waveLinearNormalized A E u) := by
  apply (hw.norm.mul_const (‖A‖ * ‖E‖)).mono'
  · exact hw.aestronglyMeasurable.smul (waveLinearNormalized_continuous A E).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun u => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (waveLinearNormalized_norm_le hA E u) (norm_nonneg _)

variable [SeparableSpace H]

theorem operatorFourierTest_remainder {w : ℝ → ℂ} (hw : Integrable w)
    {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E)
    (hE : IsHilbertSchmidt E) :
    operatorFourierTest w (A + E) - operatorFourierTest w A - operatorFourierLinear w A E =
      (weightedWaveRemainder w A E hE).operator := by
  rw [weightedWaveRemainder_operator hw hA hSAE hE,
    operatorFourierTest, operatorFourierTest, operatorFourierLinear,
    ← integral_sub (operatorFourierTest_integrable hw (hA.add hSAE))
      (operatorFourierTest_integrable hw hA),
    ← integral_sub (f := fun u : ℝ =>
      w u • waveTaylorSecond (A + E) u - w u • waveTaylorSecond A u)
      (g := fun u : ℝ => w u • waveLinearNormalized A E u)
      ((operatorFourierTest_integrable hw (hA.add hSAE)).sub
      (operatorFourierTest_integrable hw hA)) (operatorFourierLinear_integrable hw hA E)]
  apply integral_congr_ae
  have hne : ∀ᵐ u : ℝ, u ≠ 0 := by
    exact ae_iff.mpr (by simp)
  filter_upwards [hne] with u hu
  rw [← smul_sub, ← smul_sub, waveTaylorSecond_perturbation hE hu]

theorem operatorFourierTest_remainder_isTraceClass {w : ℝ → ℂ} (hw : Integrable w)
    {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E)
    (hE : IsHilbertSchmidt E) :
    IsTraceClass (operatorFourierTest w (A + E) - operatorFourierTest w A -
      operatorFourierLinear w A E) := by
  rw [operatorFourierTest_remainder hw hA hSAE hE]
  exact (weightedWaveRemainder w A E hE).traceClass

theorem operatorFourierTest_remainder_traceNorm_le {w : ℝ → ℂ} (hw : Integrable w)
    {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E)
    (hE : IsHilbertSchmidt E) :
    traceNorm (operatorFourierTest w (A + E) - operatorFourierTest w A -
      operatorFourierLinear w A E) ≤ (∫ u, ‖w u‖) * (hilbertSchmidtSq E).toReal / 2 := by
  rw [operatorFourierTest_remainder hw hA hSAE hE]
  exact weightedWaveRemainder_norm_le hw hA hSAE hE

end HighDimensionalNeumannPolya
