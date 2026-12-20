module

public import HighDimensionalNeumannPolya.ConvexRootFactorization
public import HighDimensionalNeumannPolya.ConvexLinearTrace

/-!
The signed exterior Taylor estimate for the actual convex interpolation.
The positive and negative parts use the exact high-X root factorization.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 600000 in
theorem convexDampedNumerator_highX_signed_taylor {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s H : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hH : 0 ≤ H) (haH : a ≤ H / 2 + 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, (m.symbol ξ).im = 0) (S : ℝ≥0)
    (hsupport : ∀ ξ, (S : ℝ) < ‖ξ‖ → m.symbol ξ = 0)
    (hx : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < H / 2 + 1 → m.symbol ξ = 0) :
    let P := positionProjection Ω
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    let M := m.operator volume
    IsTraceClass (P * M * P * cfc (fun z : ℂ => f z.re) A * P) ∧
      IsTraceClass (markedCyclicLinearTerm P A b M f) ∧
      ‖(operatorTrace (P * M * P * cfc (fun z : ℂ => f z.re) A * P) -
          (domainVolume (Ω : Set (Point d)) : ℂ) *
            ∫ ξ, m.symbol ξ * f (convexClassicalValue ε a t l R s r ξ)) -
        operatorTrace (markedCyclicLinearTerm P A b M f)‖ ≤
          smoothTraceFourierConstant f *
            ((Real.sqrt m.bound / Real.sqrt a) * convexHighXRootDefectConstant ε a ha δ T R H τ) ^ 2 *
              relativeHeatMass Ω hfinite := by
  dsimp only
  let P := positionProjection Ω
  let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s
  let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
  let C := A * P - P * b
  let K := (Real.sqrt m.bound / Real.sqrt a) * convexHighXRootDefectConstant ε a ha δ T R H τ
  have hwp := convexDampedNumerator_highXRootWeight_control Ω hfinite hpos hd ε ha hδ hδt
    htT hl hl2 hR hs hs1 hH haH hp r hr τ hτ (boundedSymbolPositivePart m)
    (fun ξ hξ => boundedSymbolPositivePart_zero m (hx ξ hξ))
  have hwn := convexDampedNumerator_highXRootWeight_control Ω hfinite hpos hd ε ha hδ hδt
    htT hl hl2 hR hs hs1 hH haH hp r hr τ hτ (boundedSymbolNegativePart m)
    (fun ξ hξ => boundedSymbolNegativePart_zero m (hx ξ hξ))
  have hK : 0 ≤ K := mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (convexHighXRootDefectConstant_nonneg ε a ha hδ hR H τ)
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hpsq : hilbertSchmidtNorm (C * (boundedSymbolSquareRoot (boundedSymbolPositivePart m)).operator
      volume) ^ 2 ≤ K ^ 2 * relativeHeatMass Ω hfinite := by
    exact ((sq_le_sq₀ (hilbertSchmidtNorm_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))).mpr
      hwp.2).trans_eq (by rw [mul_pow, Real.sq_sqrt hB])
  have hnsq : hilbertSchmidtNorm (C * (boundedSymbolSquareRoot (boundedSymbolNegativePart m)).operator
      volume) ^ 2 ≤ K ^ 2 * relativeHeatMass Ω hfinite := by
    exact ((sq_le_sq₀ (hilbertSchmidtNorm_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))).mpr
      hwn.2).trans_eq (by rw [mul_pow, Real.sq_sqrt hB])
  let bs := convexReferenceSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
  have hb : IsSelfAdjoint (bs.operator volume) := by
    rw [convexReferenceSymbol_operator]
    exact convexReference_selfAdjoint ε ha hδ hδt hl hR r hr s
  have h := supported_signed_marked_taylor hf hcomp hf₀ hf' Ω hfinite m bs hm hb S hsupport
    (convexDampedNumerator_selfAdjoint Ω ε ha hδ hδt hl hR r hr τ hτ s)
  have heq : bs.operator volume = b := convexReferenceSymbol_operator ε ha hδ hδt hl hR hs hs1 r hr
  have hval (ξ : Point d) : (bs.symbol ξ).re = convexClassicalValue ε a t l R s r ξ := by
    rw [convexReferenceSymbol_value]
    exact Complex.ofReal_re _
  simp only [heq, hval] at h
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hpsq hnsq)
    (smoothTraceFourierConstant_nonneg f)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end HighDimensionalNeumannPolya
