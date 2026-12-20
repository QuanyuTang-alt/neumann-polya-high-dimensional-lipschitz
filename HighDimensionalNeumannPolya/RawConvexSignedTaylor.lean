module

public import HighDimensionalNeumannPolya.RawConvexHighXDefect
public import HighDimensionalNeumannPolya.RawConvexLinearTrace

/-!
Signed Taylor comparison for the literal zero-shift raw numerator.
The two square-root weights factor through the actual high-shell root.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 600000 in
theorem rawDampedNumerator_highX_signed_taylor {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s H : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (haH : a ≤ H / 2 + 1)
    (τ : ℝ≥0) (hτ : 0 < τ) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, (m.symbol ξ).im = 0) (S : ℝ≥0)
    (hsupport : ∀ ξ, (S : ℝ) < ‖ξ‖ → m.symbol ξ = 0)
    (hx : ∀ ξ, shellX d 0 ξ < H / 2 + 1 → m.symbol ξ = 0) :
    let P := positionProjection Ω
    let A := rawConvexDampedNumerator Ω ha R τ hτ s
    let b := rawConvexReference (d := d) ha R s
    let M := m.operator volume
    IsTraceClass (P * M * P * cfc (fun z : ℂ => f z.re) A * P) ∧
      IsTraceClass (markedCyclicLinearTerm P A b M f) ∧
      ‖(operatorTrace (P * M * P * cfc (fun z : ℂ => f z.re) A * P) -
          (domainVolume (Ω : Set (Point d)) : ℂ) *
            ∫ ξ, m.symbol ξ * f (rawConvexClassicalValue a R s ξ)) -
        operatorTrace (markedCyclicLinearTerm P A b M f)‖ ≤
          smoothTraceFourierConstant f *
            ((Real.sqrt m.bound / Real.sqrt a) *
              rawHighXDefectConstant a ha R H convexHighXRootPowers τ) ^ 2 *
                relativeHeatMass Ω hfinite := by
  dsimp only
  let P := positionProjection Ω
  let A := rawConvexDampedNumerator Ω ha R τ hτ s
  let b := rawConvexReference (d := d) ha R s
  let C := A * P - P * b
  let K := (Real.sqrt m.bound / Real.sqrt a) * rawHighXDefectConstant a ha R H convexHighXRootPowers τ
  have hwp := rawDampedNumerator_highXRootWeight_control Ω hfinite hpos hd ha hR hs hs1 haH τ hτ
    (boundedSymbolPositivePart m) (fun ξ hξ => boundedSymbolPositivePart_zero m (hx ξ hξ))
  have hwn := rawDampedNumerator_highXRootWeight_control Ω hfinite hpos hd ha hR hs hs1 haH τ hτ
    (boundedSymbolNegativePart m) (fun ξ hξ => boundedSymbolNegativePart_zero m (hx ξ hξ))
  have hK : 0 ≤ K := mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (rawHighXDefectConstant_nonneg ha hR H convexHighXRootPowers τ)
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hpsq : hilbertSchmidtNorm
      (C * (boundedSymbolSquareRoot (boundedSymbolPositivePart m)).operator volume) ^ 2 ≤
      K ^ 2 * relativeHeatMass Ω hfinite :=
    ((sq_le_sq₀ (hilbertSchmidtNorm_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))).mpr
      hwp.2).trans_eq (by rw [mul_pow, Real.sq_sqrt hB])
  have hnsq : hilbertSchmidtNorm
      (C * (boundedSymbolSquareRoot (boundedSymbolNegativePart m)).operator volume) ^ 2 ≤
      K ^ 2 * relativeHeatMass Ω hfinite :=
    ((sq_le_sq₀ (hilbertSchmidtNorm_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))).mpr
      hwn.2).trans_eq (by rw [mul_pow, Real.sq_sqrt hB])
  let bs := rawConvexReferenceSymbol (d := d) ha R s
  have hb : IsSelfAdjoint (bs.operator volume) := by
    rw [rawConvexReferenceSymbol_operator]
    exact rawConvexReference_selfAdjoint ha R s
  have h := supported_signed_marked_taylor hf hcomp hf₀ hf' Ω hfinite m bs hm hb S hsupport
    (rawConvexDampedNumerator_selfAdjoint Ω ha R τ hτ s)
  have heq : bs.operator volume = b := rawConvexReferenceSymbol_operator ha R s
  have hval (ξ : Point d) : (bs.symbol ξ).re = rawConvexClassicalValue a R s ξ := by
    rw [rawConvexReferenceSymbol_value]
    exact Complex.ofReal_re _
  simp only [heq, hval] at h
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hpsq hnsq)
    (smoothTraceFourierConstant_nonneg f)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end HighDimensionalNeumannPolya
