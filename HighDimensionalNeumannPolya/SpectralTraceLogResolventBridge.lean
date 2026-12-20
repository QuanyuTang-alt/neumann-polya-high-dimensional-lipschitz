module

public import HighDimensionalNeumannPolya.SpectralTraceLogDifference

/-!
Spectral dilation connects the logarithm integrand with the actual
relative-resolvent trace error at Lambda/s. A uniform O(1/Lambda)
resolvent error therefore gives the same logarithm error bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {d : ℕ}

def scalarRelativeResolventTraceError
    (A : TraceOperator H H) (ν : Point d → ℂ) (V Λ : ℝ) : ℂ :=
  operatorTrace (relativeResolvent ((Λ⁻¹ : ℂ) • A.operator) - 1) -
    (V : ℂ) * ∫ ξ, (1 - (Λ⁻¹ : ℂ) * ν ξ)⁻¹ - 1

set_option maxHeartbeats 800000 in
theorem spectralLogKernel_dilation (A : TraceOperator H H) (ν : Point d → ℂ)
    (hν : ∀ ξ, NoPositiveRealValue (ν ξ)) (V : ℝ) {Λ s : ℝ}
    (hΛ : 0 < Λ) (hs : 0 < s)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator)) :
    (s : ℂ) * (quantumSpectralLogKernel A Λ s -
      (V : ℂ) * scalarSpectralLogKernel ν Λ s) =
        scalarRelativeResolventTraceError A ν V (Λ / s) := by
  have hscale : ((Λ / s : ℝ) : ℂ)⁻¹ = (s : ℂ) * (Λ⁻¹ : ℂ) := by
    rw [Complex.ofReal_div, inv_div, div_eq_mul_inv]
  have hunit := scaled_resolvent_segment_isUnit A.operator hA hΛ hs.le
  have hTC : IsTraceClass
      (relativeResolvent ((s : ℂ) • ((Λ⁻¹ : ℂ) • A.operator)) *
        ((Λ⁻¹ : ℂ) • A.operator)) :=
    (A.traceClass.smul (Λ⁻¹ : ℂ)).comp_left _
  have hq : (s : ℂ) * quantumSpectralLogKernel A Λ s =
      operatorTrace (relativeResolvent ((s : ℂ) • ((Λ⁻¹ : ℂ) • A.operator)) - 1) := by
    unfold quantumSpectralLogKernel
    rw [← operatorTrace_smul hTC]
    rw [← mul_smul_comm (s : ℂ)
      (relativeResolvent ((s : ℂ) • ((Λ⁻¹ : ℂ) • A.operator)))
      ((Λ⁻¹ : ℂ) • A.operator)]
    rw [relativeResolvent_mul _ hunit]
  have hn (ξ : Point d) : 1 - (s : ℂ) * ((Λ⁻¹ : ℂ) * ν ξ) ≠ 0 := by
    have hscaled : NoPositiveRealValue ((Λ⁻¹ : ℂ) * ν ξ) := by
      rw [← Complex.ofReal_inv]
      exact noPositiveRealValue_smul (hν ξ) (inv_pos.mpr hΛ)
    exact Complex.slitPlane_ne_zero (one_sub_scalar_mem_slitPlane hscaled hs.le)
  have hc : (s : ℂ) * scalarSpectralLogKernel ν Λ s =
      ∫ ξ, (1 - (s : ℂ) * ((Λ⁻¹ : ℂ) * ν ξ))⁻¹ - 1 := by
    unfold scalarSpectralLogKernel
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ => by
      change (s : ℂ) * (((Λ⁻¹ : ℂ) * ν ξ) *
        (1 - (s : ℂ) * ((Λ⁻¹ : ℂ) * ν ξ))⁻¹) =
          (1 - (s : ℂ) * ((Λ⁻¹ : ℂ) * ν ξ))⁻¹ - 1
      rw [← mul_assoc]
      have he : (s : ℂ) * ((Λ⁻¹ : ℂ) * ν ξ) =
          1 - (1 - (s : ℂ) * ((Λ⁻¹ : ℂ) * ν ξ)) := by ring
      calc
        _ = (1 - (1 - (s : ℂ) * ((Λ⁻¹ : ℂ) * ν ξ))) *
            (1 - (s : ℂ) * ((Λ⁻¹ : ℂ) * ν ξ))⁻¹ :=
          congrArg (fun z : ℂ => z * (1 - (s : ℂ) * ((Λ⁻¹ : ℂ) * ν ξ))⁻¹) he
        _ = _ := by rw [sub_mul, one_mul, mul_inv_cancel₀ (hn ξ)]
  unfold scalarRelativeResolventTraceError
  rw [hscale, ← smul_smul]
  have hscalar : (∫ ξ, (1 - ((s : ℂ) * (Λ⁻¹ : ℂ)) * ν ξ)⁻¹ - 1) =
      ∫ ξ, (1 - (s : ℂ) * ((Λ⁻¹ : ℂ) * ν ξ))⁻¹ - 1 := by
    simp only [mul_assoc]
  rw [hscalar, ← hq, ← hc]
  ring

theorem spectralLogKernel_norm_le_of_relative_error (A : TraceOperator H H)
    (ν : Point d → ℂ) (hν : ∀ ξ, NoPositiveRealValue (ν ξ)) (V : ℝ)
    {Λ Λ₀ C : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator))
    (hb : ∀ L : ℝ, Λ₀ ≤ L → ‖scalarRelativeResolventTraceError A ν V L‖ ≤ L⁻¹ * C) :
    ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖quantumSpectralLogKernel A Λ s - (V : ℂ) * scalarSpectralLogKernel ν Λ s‖ ≤ Λ⁻¹ * C := by
  intro s hs
  have hΛpos : 0 < Λ := hΛ₀.trans_le hΛ
  have hL : Λ₀ ≤ Λ / s := hΛ.trans ((le_div_iff₀ hs.1).mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2 hΛpos.le))
  have h := hb (Λ / s) hL
  rw [← spectralLogKernel_dilation A ν hν V hΛpos hs.1 hA, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1] at h
  apply (mul_le_mul_iff_right₀ hs.1).mp
  exact h.trans_eq (by rw [inv_div, div_eq_mul_inv]; ring)

theorem spectralTraceLogDifference_norm_le_of_relative_error (A : TraceOperator H H)
    {ν : Point d → ℂ} {K : Set (Point d)} (hν : Continuous ν) (hK : IsCompact K)
    (hsupp : ∀ ξ, ξ ∉ K → ν ξ = 0) (hpos : ∀ ξ, NoPositiveRealValue (ν ξ))
    (V : ℝ) {Λ Λ₀ C : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator))
    (hb : ∀ L : ℝ, Λ₀ ≤ L → ‖scalarRelativeResolventTraceError A ν V L‖ ≤ L⁻¹ * C) :
    ‖spectralTraceLogDifference A ν V Λ‖ ≤ Λ⁻¹ * C :=
  spectralTraceLogDifference_norm_le A hν hK hsupp hpos V (hΛ₀.trans_le hΛ) hA
    (spectralLogKernel_norm_le_of_relative_error A ν hpos V hΛ₀ hΛ hA hb)

end HighDimensionalNeumannPolya
