module

public import HighDimensionalNeumannPolya.WaveDifferenceNuclear

/-!
A difference of two first variations has two Hilbert--Schmidt factors.
The nonsingular nuclear representation controls the difference by
`HS(B-A) HS(D)` without an operator-norm cost for the perturbation.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

def waveDerivativeDifferenceIntegrand (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u r : ℝ) :
    TraceOperator H H :=
  ((1 - r : ℝ) : ℂ) • TraceOperator.compRight (operatorWave B (r * u))
      (waveDifferenceLeft A B D hF hD ((1 - r) * u)) +
    (r : ℂ) • TraceOperator.compLeft (operatorWave A ((1 - r) * u))
      (waveDifferenceRight A B D hF hD (r * u))

theorem waveDerivativeDifferenceIntegrand_continuous (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) :
    Continuous (fun p : ℝ × ℝ => waveDerivativeDifferenceIntegrand A B D hF hD p.1 p.2) := by
  have hL : Continuous (fun p : ℝ × ℝ =>
      TraceOperator.compRight (operatorWave B (p.2 * p.1))
        (waveDifferenceLeft A B D hF hD ((1 - p.2) * p.1))) := by
    apply TraceOperator.continuous_compRight
    · exact (operatorWave_continuous B).comp (continuous_snd.mul continuous_fst)
    exact (waveDifferenceLeft_continuous A B D hF hD).comp
      ((continuous_const.sub continuous_snd).mul continuous_fst)
  have hR : Continuous (fun p : ℝ × ℝ =>
      TraceOperator.compLeft (operatorWave A ((1 - p.2) * p.1))
        (waveDifferenceRight A B D hF hD (p.2 * p.1))) := by
    apply TraceOperator.continuous_compLeft
    · exact (operatorWave_continuous A).comp
        ((continuous_const.sub continuous_snd).mul continuous_fst)
    exact (waveDifferenceRight_continuous A B D hF hD).comp
      (continuous_snd.mul continuous_fst)
  exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).smul hL).add
    ((Complex.continuous_ofReal.comp continuous_snd).smul hR)

theorem waveDerivativeDifferenceIntegrand_norm_le {A B D : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D)
    (u : ℝ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ‖waveDerivativeDifferenceIntegrand A B D hF hD u r‖ ≤
      hilbertSchmidtNorm (B - A) * hilbertSchmidtNorm D := by
  let K := hilbertSchmidtNorm (B - A) * hilbertSchmidtNorm D
  have hL : ‖TraceOperator.compRight (operatorWave B (r * u))
      (waveDifferenceLeft A B D hF hD ((1 - r) * u))‖ ≤ K := by
    apply (traceNorm_comp_right_le
      (waveDifferenceLeft A B D hF hD ((1 - r) * u)).traceClass _).trans
    change ‖operatorWave B _‖ * ‖waveDifferenceLeft A B D hF hD _‖ ≤ K
    calc
      _ ≤ 1 * K := by
        gcongr
        · exact norm_operatorWave_le hB _
        · exact waveDifferenceLeft_norm_le hA hB hF hD _
      _ = _ := one_mul _
  have hR : ‖TraceOperator.compLeft (operatorWave A ((1 - r) * u))
      (waveDifferenceRight A B D hF hD (r * u))‖ ≤ K := by
    apply (traceNorm_comp_left_le
      (waveDifferenceRight A B D hF hD (r * u)).traceClass _).trans
    change ‖operatorWave A _‖ * ‖waveDifferenceRight A B D hF hD _‖ ≤ K
    calc
      _ ≤ 1 * K := by
        gcongr
        · exact norm_operatorWave_le hA _
        · exact waveDifferenceRight_norm_le hA hB hF hD _
      _ = _ := one_mul _
  unfold waveDerivativeDifferenceIntegrand
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hr.2), abs_of_nonneg hr.1.le]
  calc
    _ ≤ (1 - r) * K + r * K :=
      add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hr.2))
        (mul_le_mul_of_nonneg_left hR hr.1.le)
    _ = _ := by dsimp only [K]; ring

def waveDerivativeDifference (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u : ℝ) :
    TraceOperator H H :=
  ∫ r in (0 : ℝ)..1, waveDerivativeDifferenceIntegrand A B D hF hD u r

theorem waveDerivativeDifference_continuous (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) :
    Continuous (waveDerivativeDifference A B D hF hD) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (waveDerivativeDifferenceIntegrand_continuous A B D hF hD) 0 1

theorem waveDerivativeDifference_norm_le {A B D : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u : ℝ) :
    ‖waveDerivativeDifference A B D hF hD u‖ ≤
      hilbertSchmidtNorm (B - A) * hilbertSchmidtNorm D := by
  simpa only [waveDerivativeDifference, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun r hr => waveDerivativeDifferenceIntegrand_norm_le hA hB hF hD u (by
        simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr))

theorem waveDerivativeDifferenceIntegrand_operator_identity (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u r : ℝ) :
    ((u : ℂ) * Complex.I) • (waveDerivativeDifferenceIntegrand A B D hF hD u r).operator =
      operatorWave B ((1 - r) * u) * D * operatorWave B (r * u) -
        operatorWave A ((1 - r) * u) * D * operatorWave A (r * u) := by
  have hs : (u : ℂ) * Complex.I * ((1 - r : ℝ) : ℂ) =
      ((((1 - r) * u : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_mul]; ring
  have hr : (u : ℂ) * Complex.I * (r : ℂ) =
      (((r * u : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_mul]; ring
  simp only [waveDerivativeDifferenceIntegrand, TraceOperator.operator_add,
    TraceOperator.operator_smul, TraceOperator.compRight_operator,
    TraceOperator.compLeft_operator, ← ContinuousLinearMap.mul_def]
  rw [smul_add, smul_smul, smul_smul, hs, hr,
    ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm,
    waveDifferenceLeft_operator_identity, waveDifferenceRight_operator_identity]
  noncomm_ring

theorem waveDerivativeDifference_operator_identity (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u : ℝ) :
    (((u : ℂ) * Complex.I) ^ 2) • (waveDerivativeDifference A B D hF hD u).operator =
      waveLinearTerm B D u - waveLinearTerm A D u := by
  have hmap : Continuous (fun r : ℝ => (u, r)) := continuous_const.prodMk continuous_id
  have ht : Continuous (fun r : ℝ => waveDerivativeDifferenceIntegrand A B D hF hD u r) := by
    convert (waveDerivativeDifferenceIntegrand_continuous (H := H) A B D hF hD).comp
      hmap using 1
    rfl
  have hA : Continuous (fun r : ℝ =>
      operatorWave A ((1 - r) * u) * D * operatorWave A (r * u)) :=
    (((operatorWave_continuous A).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous A).comp (continuous_id.mul continuous_const))
  have hB : Continuous (fun r : ℝ =>
      operatorWave B ((1 - r) * u) * D * operatorWave B (r * u)) :=
    (((operatorWave_continuous B).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous B).comp (continuous_id.mul continuous_const))
  rw [waveDerivativeDifference, traceOperator_intervalIntegral (ht.intervalIntegrable 0 1),
    pow_two, ← smul_smul, ← intervalIntegral.integral_smul]
  simp_rw [waveDerivativeDifferenceIntegrand_operator_identity]
  rw [intervalIntegral.integral_sub (hB.intervalIntegrable 0 1) (hA.intervalIntegrable 0 1),
    smul_sub]
  rfl

theorem waveLinearNormalized_sub {A B D : H →L[ℂ] H}
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) {u : ℝ} (hu : u ≠ 0) :
    waveLinearNormalized B D u - waveLinearNormalized A D u =
      (waveDerivativeDifference A B D hF hD u).operator := by
  apply smul_right_injective _
    (pow_ne_zero 2 (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero))
  dsimp only
  rw [smul_sub, waveLinearNormalized_identity, waveLinearNormalized_identity,
    waveDerivativeDifference_operator_identity]
  abel

def weightedWaveDerivativeDifference (w : ℝ → ℂ) (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) : TraceOperator H H :=
  ∫ u, w u • waveDerivativeDifference A B D hF hD u

theorem weightedWaveDerivativeDifference_integrable {w : ℝ → ℂ} (hw : Integrable w)
    {A B D : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) :
    Integrable (fun u => w u • waveDerivativeDifference A B D hF hD u) := by
  apply (hw.norm.mul_const (hilbertSchmidtNorm (B - A) * hilbertSchmidtNorm D)).mono'
  · exact hw.aestronglyMeasurable.smul
      (waveDerivativeDifference_continuous A B D hF hD).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun u => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (waveDerivativeDifference_norm_le hA hB hF hD u)
      (norm_nonneg _)

theorem weightedWaveDerivativeDifference_norm_le {w : ℝ → ℂ} (hw : Integrable w)
    {A B D : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) :
    ‖weightedWaveDerivativeDifference w A B D hF hD‖ ≤
      (∫ u, ‖w u‖) * hilbertSchmidtNorm (B - A) * hilbertSchmidtNorm D := by
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ u, ‖w u‖ * (hilbertSchmidtNorm (B - A) * hilbertSchmidtNorm D) :=
      integral_mono (weightedWaveDerivativeDifference_integrable hw hA hB hF hD).norm
        (hw.norm.mul_const _) (fun u => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (waveDerivativeDifference_norm_le hA hB hF hD u)
            (norm_nonneg _))
    _ = _ := by rw [integral_mul_const]; ring

theorem operatorFourierLinear_sub_generators {w : ℝ → ℂ} (hw : Integrable w)
    {A B D : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) :
    operatorFourierLinear w B D - operatorFourierLinear w A D =
      (weightedWaveDerivativeDifference w A B D hF hD).operator := by
  rw [weightedWaveDerivativeDifference,
    TraceOperator.operator_integral (weightedWaveDerivativeDifference_integrable hw hA hB hF hD)]
  simp only [TraceOperator.operator_smul]
  rw [operatorFourierLinear, operatorFourierLinear,
    ← integral_sub (operatorFourierLinear_integrable hw hB D)
      (operatorFourierLinear_integrable hw hA D)]
  apply integral_congr_ae
  have hne : ∀ᵐ u : ℝ, u ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with u hu
  rw [← smul_sub, waveLinearNormalized_sub hF hD hu]

end HighDimensionalNeumannPolya
