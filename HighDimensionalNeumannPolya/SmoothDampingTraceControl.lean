module

public import HighDimensionalNeumannPolya.SmoothHilbertSchmidtTrace
public import HighDimensionalNeumannPolya.OperatorNormTriangles

/-!
A smooth damping replacement from the actual linear trace and the
Hilbert--Schmidt Taylor remainder. The only trace-class term supplied
separately is the position-first kernel trace; no cyclic trace identity
for a non-trace-class generator is used.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem trace_linear_of_position_and_defects {Z F P Δ : H →L[ℂ] H}
    {B τ C₂ C₁ Cg Cc : ℝ}
    (hB : 0 ≤ B) (_hτ : 0 ≤ τ) (_hC₂ : 0 ≤ C₂) (hCg : 0 ≤ Cg) (hCc : 0 ≤ Cc)
    (hΔ : IsHilbertSchmidt Δ) (hnΔ : hilbertSchmidtNorm Δ ≤ τ * C₂ * Real.sqrt B)
    (hG : IsHilbertSchmidt (Z - F * P))
    (hnG : hilbertSchmidtNorm (Z - F * P) ≤ Cg * Real.sqrt B)
    (hc : IsHilbertSchmidt (F * P - P * F))
    (hnc : hilbertSchmidtNorm (F * P - P * F) ≤ Cc * Real.sqrt B)
    (hP : IsTraceClass (P * F * Δ))
    (hnP : ‖operatorTrace (P * F * Δ)‖ ≤ τ * C₁ * B) :
    IsTraceClass (Z * Δ) ∧
      ‖operatorTrace (Z * Δ)‖ ≤ τ * ((Cg + Cc) * C₂ + C₁) * B := by
  have he : Z * Δ = (Z - F * P) * Δ + P * F * Δ + (F * P - P * F) * Δ := by
    noncomm_ring
  have hgΔ := hilbertSchmidt_mul_isTraceClass hG hΔ
  have hcΔ := hilbertSchmidt_mul_isTraceClass hc hΔ
  have hprod {Y : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
      (hY : IsHilbertSchmidt Y) (hnY : hilbertSchmidtNorm Y ≤ C * Real.sqrt B) :
      ‖operatorTrace (Y * Δ)‖ ≤ τ * C * C₂ * B := by
    apply (norm_operatorTrace_le_traceNorm (hilbertSchmidt_mul_isTraceClass hY hΔ)).trans
    apply (traceNorm_hilbertSchmidt_mul_le hY hΔ).trans
    exact (mul_le_mul hnY hnΔ (hilbertSchmidtNorm_nonneg Δ)
      (mul_nonneg hC (Real.sqrt_nonneg B))).trans_eq (by
        calc
          _ = τ * C * C₂ * Real.sqrt B ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hB])
  have hg := hprod hCg hG hnG
  have hc' := hprod hCc hc hnc
  rw [he]
  refine ⟨(hgΔ.add hP).add hcΔ, ?_⟩
  rw [operatorTrace_add (hgΔ.add hP) hcΔ, operatorTrace_add hgΔ hP]
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hg hnP)) hc')).trans_eq (by ring)

theorem smooth_trace_damping_replacement {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {A Δ F P : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hSAΔ : IsSelfAdjoint Δ) (hHSA : IsHilbertSchmidt A)
    {B τ C₂ C₁ Cg Cc : ℝ}
    (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hC₂ : 0 ≤ C₂) (hCg : 0 ≤ Cg) (hCc : 0 ≤ Cc)
    (hΔ : IsHilbertSchmidt Δ) (hnΔ : hilbertSchmidtNorm Δ ≤ τ * C₂ * Real.sqrt B)
    (hG : IsHilbertSchmidt (cfc (fun z : ℂ => deriv f z.re) A - F * P))
    (hnG : hilbertSchmidtNorm (cfc (fun z : ℂ => deriv f z.re) A - F * P) ≤
      Cg * Real.sqrt B)
    (hc : IsHilbertSchmidt (F * P - P * F))
    (hnc : hilbertSchmidtNorm (F * P - P * F) ≤ Cc * Real.sqrt B)
    (hP : IsTraceClass (P * F * Δ))
    (hnP : ‖operatorTrace (P * F * Δ)‖ ≤ τ * C₁ * B) :
    IsTraceClass (cfc (fun z : ℂ => f z.re) A) ∧
      IsTraceClass (cfc (fun z : ℂ => f z.re) (A + Δ)) ∧
      ‖operatorTrace (cfc (fun z : ℂ => f z.re) (A + Δ)) -
        operatorTrace (cfc (fun z : ℂ => f z.re) A)‖ ≤
          τ * ((Cg + Cc) * C₂ + C₁ + smoothTraceFourierConstant f * C₂ ^ 2 / 2) * B := by
  have hlin := trace_linear_of_position_and_defects hB hτ hC₂ hCg hCc
    hΔ hnΔ hG hnG hc hnc hP hnP
  have htaylor := smoothHilbertSchmidt_trace_taylor_bound hf hcomp hf₀ hf'
    hA hSAΔ hHSA hΔ
  have hsq := pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg Δ) hnΔ 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hB] at hsq
  have hτsq : τ ^ 2 ≤ τ := by nlinarith only [hτ, hτ1]
  have hK := smoothTraceFourierConstant_nonneg f
  have hrem : smoothTraceFourierConstant f * hilbertSchmidtNorm Δ ^ 2 / 2 ≤
      τ * (smoothTraceFourierConstant f * C₂ ^ 2 / 2) * B := by
    calc
      _ ≤ smoothTraceFourierConstant f * (τ ^ 2 * C₂ ^ 2 * B) / 2 := by gcongr
      _ ≤ smoothTraceFourierConstant f * (τ * C₂ ^ 2 * B) / 2 := by gcongr
      _ = _ := by ring
  refine ⟨smoothHilbertSchmidt_cfc_isTraceClass hf hcomp hf₀ hf' hA hHSA,
    smoothHilbertSchmidt_cfc_isTraceClass hf hcomp hf₀ hf' (hA.add hSAΔ) (hHSA.add hΔ), ?_⟩
  have he : operatorTrace (cfc (fun z : ℂ => f z.re) (A + Δ)) -
      operatorTrace (cfc (fun z : ℂ => f z.re) A) =
        (operatorTrace (cfc (fun z : ℂ => f z.re) (A + Δ)) -
          operatorTrace (cfc (fun z : ℂ => f z.re) A) -
            operatorTrace (cfc (fun z : ℂ => deriv f z.re) A * Δ)) +
          operatorTrace (cfc (fun z : ℂ => deriv f z.re) A * Δ) := by abel
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add (htaylor.trans hrem) hlin.2)).trans_eq (by ring)

end HighDimensionalNeumannPolya
