module

public import HighDimensionalNeumannPolya.NuclearLogTraceDirection
public import HighDimensionalNeumannPolya.OriginalSignedTraceLog

/-!
Integration of the principal trace logarithm along an arbitrary affine
nuclear segment. The perturbation need not commute with the base operator.
The spectral version retains the exact factor of the positive threshold.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya.TraceOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuousOn_affine_relativeResolvent (A B : TraceOperator H H)
    (hA : ∀ θ ∈ Icc (0 : ℝ) 1, IsUnit (1 - (A + (θ : ℂ) • B).operator)) :
    ContinuousOn (fun θ : ℝ => relativeResolvent (A + (θ : ℂ) • B).operator)
      (Icc 0 1) := by
  have hc : Continuous (fun θ : ℝ => 1 - (A + (θ : ℂ) • B).operator) := by
    simp only [operator_add, operator_smul]
    fun_prop
  intro θ hθ
  have hi : ContinuousAt Ring.inverse (1 - (A + (θ : ℂ) • B).operator) := by
    rcases hA θ hθ with ⟨v, hv⟩
    rw [← hv]
    exact NormedRing.inverse_continuousAt v
  exact ContinuousAt.comp_continuousWithinAt
    (f := fun θ : ℝ => 1 - (A + (θ : ℂ) • B).operator) (g := Ring.inverse)
    hi hc.continuousAt.continuousWithinAt

theorem affineResolvent_trace_intervalIntegrable (A B : TraceOperator H H)
    (hA : ∀ θ ∈ Icc (0 : ℝ) 1, IsUnit (1 - (A + (θ : ℂ) • B).operator)) :
    IntervalIntegrable (fun θ : ℝ =>
      operatorTrace (relativeResolvent (A + (θ : ℂ) • B).operator * B.operator))
      volume 0 1 := by
  have hc := trace.continuous.comp_continuousOn
    ((fixedCompLeft B).continuous.comp_continuousOn
      (continuousOn_affine_relativeResolvent A B hA))
  exact hc.intervalIntegrable_of_Icc (by norm_num)

theorem hasDerivAt_trace_logOneSub_affine_real (A B : TraceOperator H H) (θ : ℝ)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (1 - (s : ℂ) • (A + (θ : ℂ) • B).operator)) :
    HasDerivAt (fun t : ℝ => operatorTrace (logOneSub (A + (t : ℂ) • B)).operator)
      (-operatorTrace (relativeResolvent (A + (θ : ℂ) • B).operator * B.operator)) θ := by
  simpa only [Function.comp_def] using
    (hasDerivAt_trace_logOneSub_affine A B (θ : ℂ) hA).comp_ofReal

theorem trace_logOneSub_affine_difference (A B : TraceOperator H H)
    (hA : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (1 - (s : ℂ) • (A + (θ : ℂ) • B).operator)) :
    operatorTrace (logOneSub (A + B)).operator - operatorTrace (logOneSub A).operator =
      -∫ θ : ℝ in 0..1,
        operatorTrace (relativeResolvent (A + (θ : ℂ) • B).operator * B.operator) := by
  have hu : ∀ θ ∈ Icc (0 : ℝ) 1, IsUnit (1 - (A + (θ : ℂ) • B).operator) := by
    intro θ hθ
    simpa only [Complex.ofReal_one, one_smul] using hA θ hθ 1 (by norm_num)
  have hi := affineResolvent_trace_intervalIntegrable A B hu
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ hθ => hasDerivAt_trace_logOneSub_affine_real A B θ
      (hA θ ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hθ))) hi.neg
  simpa only [intervalIntegral.integral_neg, Complex.ofReal_one, Complex.ofReal_zero,
    one_smul, zero_smul, add_zero] using he.symm

def spectralAffineTraceKernel (A B : TraceOperator H H) (Λ θ : ℝ) : ℂ :=
  operatorTrace (relativeResolvent ((Λ⁻¹ : ℂ) • (A + (θ : ℂ) • B).operator) * B.operator)

theorem trace_spectralLog_affine_difference (A B : TraceOperator H H) {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hA : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (A + (θ : ℂ) • B).operator)) :
    operatorTrace (spectralLog (A + B) Λ).operator -
        operatorTrace (spectralLog A Λ).operator =
      -(Λ⁻¹ : ℂ) * ∫ θ : ℝ in 0..1, spectralAffineTraceKernel A B Λ θ := by
  let C : TraceOperator H H := (Λ⁻¹ : ℂ) • A
  let D : TraceOperator H H := (Λ⁻¹ : ℂ) • B
  have hCD (θ : ℝ) :
      (C + (θ : ℂ) • D).operator = (Λ⁻¹ : ℂ) • (A + (θ : ℂ) • B).operator := by
    simp only [C, D, operator_add, operator_smul, smul_add, smul_smul]
    congr 1
    rw [mul_comm]
  have hu : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (1 - (s : ℂ) • (C + (θ : ℂ) • D).operator) := by
    intro θ hθ s hs
    rw [hCD]
    exact scaled_resolvent_segment_isUnit _ (hA θ hθ) hΛ hs.1
  have he := trace_logOneSub_affine_difference C D hu
  have hk (θ : ℝ) : operatorTrace
      (relativeResolvent (C + (θ : ℂ) • D).operator * D.operator) =
      (Λ⁻¹ : ℂ) * spectralAffineTraceKernel A B Λ θ := by
    rw [hCD]
    change operatorTrace (_ * ((Λ⁻¹ : ℂ) • B.operator)) = _
    rw [mul_smul_comm]
    have ht : IsTraceClass
        (relativeResolvent ((Λ⁻¹ : ℂ) • (A + (θ : ℂ) • B).operator) * B.operator) :=
      B.traceClass.comp_left _
    rw [operatorTrace_smul ht]
    rfl
  simp_rw [hk] at he
  rw [intervalIntegral.integral_const_mul] at he
  simpa only [C, D, ← smul_add, spectralLog, neg_mul] using he

theorem trace_spectralLog_affine_norm_le (A B : TraceOperator H H) {Λ C : ℝ}
    (hΛ : 0 < Λ)
    (hA : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (A + (θ : ℂ) • B).operator))
    (hb : ∀ θ ∈ Ioc (0 : ℝ) 1, ‖spectralAffineTraceKernel A B Λ θ‖ ≤ C) :
    ‖operatorTrace (spectralLog (A + B) Λ).operator -
      operatorTrace (spectralLog A Λ).operator‖ ≤ Λ⁻¹ * C := by
  rw [trace_spectralLog_affine_difference A B hΛ hA, norm_mul, norm_neg,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛ]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hΛ.le)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun θ hθ => hb θ ((uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hθ))
  simpa only [sub_zero, abs_one, mul_one] using hi

theorem trace_spectralLog_two_segments (T U Y : TraceOperator H H) {Λ : ℝ}
    (hΛ : 0 < Λ)
    (h₁ : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (T + (θ : ℂ) • U).operator))
    (h₂ : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (T + U + (θ : ℂ) • Y).operator)) :
    operatorTrace (spectralLog (T + U + Y) Λ).operator -
        operatorTrace (spectralLog T Λ).operator =
      -(Λ⁻¹ : ℂ) * ((∫ θ : ℝ in 0..1, spectralAffineTraceKernel T U Λ θ) +
        ∫ θ : ℝ in 0..1, spectralAffineTraceKernel (T + U) Y Λ θ) := by
  have he₁ := trace_spectralLog_affine_difference T U hΛ h₁
  have he₂ := trace_spectralLog_affine_difference (T + U) Y hΛ h₂
  rw [mul_add]
  linear_combination he₁ + he₂

theorem trace_spectralLog_two_segments_norm_le (T U Y : TraceOperator H H) {Λ C₁ C₂ : ℝ}
    (hΛ : 0 < Λ)
    (h₁ : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (T + (θ : ℂ) • U).operator))
    (h₂ : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (T + U + (θ : ℂ) • Y).operator))
    (hb₁ : ∀ θ ∈ Ioc (0 : ℝ) 1, ‖spectralAffineTraceKernel T U Λ θ‖ ≤ C₁)
    (hb₂ : ∀ θ ∈ Ioc (0 : ℝ) 1, ‖spectralAffineTraceKernel (T + U) Y Λ θ‖ ≤ C₂) :
    ‖operatorTrace (spectralLog (T + U + Y) Λ).operator -
      operatorTrace (spectralLog T Λ).operator‖ ≤ Λ⁻¹ * (C₁ + C₂) := by
  have he : operatorTrace (spectralLog (T + U + Y) Λ).operator -
      operatorTrace (spectralLog T Λ).operator =
      (operatorTrace (spectralLog (T + U) Λ).operator -
        operatorTrace (spectralLog T Λ).operator) +
      (operatorTrace (spectralLog (T + U + Y) Λ).operator -
        operatorTrace (spectralLog (T + U) Λ).operator) := by abel
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add (trace_spectralLog_affine_norm_le T U hΛ h₁ hb₁)
      (trace_spectralLog_affine_norm_le (T + U) Y hΛ h₂ hb₂)).trans_eq (by ring))

end HighDimensionalNeumannPolya.TraceOperator
