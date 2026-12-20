module

public import HighDimensionalNeumannPolya.ConvexMarkedComparison
public import HighDimensionalNeumannPolya.HighXRootFactorization

/-!
The unretained root is unchanged by convex interpolation. Its exact
high-X factorization controls square roots of arbitrary bounded
exterior weights without differentiating those square roots.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def convexHighXRootPowers : ConvexRetainedPowers := ⟨⟨0, 0, 0⟩, 0, 0⟩

theorem convexHighXRootSymbol_operator_eq (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R s H : ℝ) :
    (convexMarkedRetainedSymbol ε a ha t l ht hl r hr R s .highX H
      convexHighXRootPowers).operator volume =
        (fixedProductMarkedRetainedSymbol ε a ha t l ht hl r hr R .highX H
          highXRootRetainedPowers).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (physicalConvexMarkedRetainedProduct ε a t l r R s .highX H
      convexHighXRootPowers (physicalMomentum ξ) : ℂ) =
    (physicalMarkedRetainedProduct ε a t l r R .highX H
      highXRootRetainedPowers (physicalMomentum ξ) : ℂ)
  simp only [physicalConvexMarkedRetainedProduct, physicalMarkedRetainedProduct,
    physicalHighXCutoff, physicalConvexRetainedProduct, physicalFixedRetainedProduct,
    physicalConvexIncrementPower, physicalConvexLowXPower, physicalLowXPower,
    convexHighXRootPowers, highXRootRetainedPowers, pow_zero, mul_one]

theorem convexHighXRootSymbol_factor (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R s H : ℝ)
    (haH : a ≤ H / 2 + 1) (m : BoundedSymbol (Point d))
    (hx : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < H / 2 + 1 → m.symbol ξ = 0) :
    (boundedSymbolSquareRoot m).operator volume =
      (convexMarkedRetainedSymbol ε a ha t l ht hl r hr R s .highX H
        convexHighXRootPowers).operator volume *
          (boundedSymbolRootQuotient m (frozenXSymbol ε ((d : ℝ) / 2) t)
            (frozenXSymbol_continuous ε _ t).measurable a ha).operator volume := by
  rw [convexHighXRootSymbol_operator_eq]
  exact highXRootRetainedSymbol_factor ε ha ht hl r hr R H haH m hx

def convexHighXRootDefectConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R H : ℝ) (τ : ℝ≥0) : ℝ :=
  fixedProductMarkGain ε .highX H *
      convexRetainedMarkedDefectConstant ε a ha δ T R .highX convexHighXRootPowers τ +
    Real.sqrt (fixedProductMarkGain ε .highX H) *
      Real.sqrt (convexRetainedMarkedDampedSquareConstant ε a ha δ T .highX
        (convexHighXRootPowers.advance fixedLowXRootPowers) fixedLowXRootPowers)

theorem convexHighXRootDefectConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    {δ T R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (H : ℝ) (τ : ℝ≥0) :
    0 ≤ convexHighXRootDefectConstant ε a ha δ T R H τ :=
  add_nonneg (mul_nonneg (fixedProductMarkGain_pos ε .highX H).le
    (convexRetainedMarkedDefectConstant_nonneg ε a ha hδ hR .highX convexHighXRootPowers τ))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem convexDampedNumerator_highXRootWeight_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s H : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hH : 0 ≤ H) (haH : a ≤ H / 2 + 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (m : BoundedSymbol (Point d))
    (hx : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < H / 2 + 1 → m.symbol ξ = 0) :
    let P := positionProjection Ω
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    let W := (boundedSymbolSquareRoot m).operator volume
    IsHilbertSchmidt ((A * P - P * b) * W) ∧
      hilbertSchmidtNorm ((A * P - P * b) * W) ≤
        (Real.sqrt m.bound / Real.sqrt a) * convexHighXRootDefectConstant ε a ha δ T R H τ *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  dsimp only
  rw [convexHighXRootSymbol_factor ε ha (hδ.trans_le hδt) hl r hr R s H haH m hx, ← mul_assoc]
  have hm := convexDampedNumerator_markedDefect_control Ω hfinite hpos hd ε ha hδ hδt
    htT hl hl2 hR hs hs1 hp r hr .highX hH convexHighXRootPowers τ hτ
  have hn := boundedSymbolRootQuotient_norm_le volume m
    (frozenXSymbol ε ((d : ℝ) / 2) t) (frozenXSymbol_continuous ε _ t).measurable ha
  refine ⟨hm.1.comp_right _, ?_⟩
  exact (hilbertSchmidtNorm_comp_right_le hm.1 _).trans
    ((mul_le_mul hn hm.2 (hilbertSchmidtNorm_nonneg _)
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq (by
        dsimp only [convexHighXRootDefectConstant]; ring))

end HighDimensionalNeumannPolya
