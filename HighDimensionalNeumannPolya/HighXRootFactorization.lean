module

public import HighDimensionalNeumannPolya.FixedRetainedMarkedComparison
public import HighDimensionalNeumannPolya.SignedMarkedTaylor

/-!
Divide the literal square-root weight by a root with a positive lower
bound. On its high-X support this gives an exact factorization through
the smooth marked source multiplier, and therefore an actual relative
Hilbert--Schmidt estimate. No differentiability of the weight is required.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

def boundedSymbolRootQuotient (m : BoundedSymbol α) (x : α → ℝ)
    (hx : Measurable x) (a : ℝ) (ha : 0 < a) : BoundedSymbol α where
  symbol ξ := (Real.sqrt (m.symbol ξ).re / Real.sqrt (max a (x ξ)) : ℝ)
  measurable := Complex.measurable_ofReal.comp
    ((Real.continuous_sqrt.measurable.comp (Complex.measurable_re.comp m.measurable)).div
      (Real.continuous_sqrt.measurable.comp (measurable_const.max hx)))
  bound := ⟨Real.sqrt m.bound / Real.sqrt a,
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hn := Real.sqrt_le_sqrt ((Complex.re_le_norm _).trans (m.norm_le ξ))
    have hd := Real.sqrt_le_sqrt (le_max_left a (x ξ))
    exact (div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr ha) hd)

theorem boundedSymbolRootQuotient_norm_le (μ : Measure α) (m : BoundedSymbol α)
    (x : α → ℝ) (hx : Measurable x) {a : ℝ} (ha : 0 < a) :
    ‖(boundedSymbolRootQuotient m x hx a ha).operator μ‖ ≤
      Real.sqrt m.bound / Real.sqrt a :=
  (boundedSymbolRootQuotient m x hx a ha).norm_operator_le μ

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def highXRootRetainedPowers : FixedProductRetainedPowers := ⟨⟨0, 0, 0⟩, 0⟩

theorem highXRootRetainedSymbol_value (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R H : ℝ) (ξ : Point d) :
    (fixedProductMarkedRetainedSymbol ε a ha t l ht hl r hr R .highX H
      highXRootRetainedPowers).symbol ξ =
        (frozenRootSymbol ε a t ξ *
          Real.smoothTransition (frozenXSymbol ε ((d : ℝ) / 2) t ξ - H / 2) : ℝ) := by
  change (physicalMarkedRetainedProduct ε a t l r R .highX H
    highXRootRetainedPowers (physicalMomentum ξ) : ℂ) = _
  simp only [physicalMarkedRetainedProduct, physicalHighXCutoff, physicalFixedRetainedProduct,
    physicalLowXPower, physicalFixedProduct, highXRootRetainedPowers, Nat.zero_add, pow_zero, pow_one,
    one_mul, mul_one, physicalHighMark, physicalRootSymbol_physicalMomentum,
    physicalXSymbol_physicalMomentum]

theorem highXRootRetainedSymbol_factor (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R H : ℝ)
    (haH : a ≤ H / 2 + 1) (m : BoundedSymbol (Point d))
    (hs : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < H / 2 + 1 → m.symbol ξ = 0) :
    (boundedSymbolSquareRoot m).operator volume =
      (fixedProductMarkedRetainedSymbol ε a ha t l ht hl r hr R .highX H
        highXRootRetainedPowers).operator volume *
          (boundedSymbolRootQuotient m (frozenXSymbol ε ((d : ℝ) / 2) t)
            (frozenXSymbol_continuous ε _ t).measurable a ha).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  dsimp only [boundedSymbolMul]
  rw [highXRootRetainedSymbol_value ε ha ht hl r hr R H ξ]
  by_cases hξ : frozenXSymbol ε ((d : ℝ) / 2) t ξ < H / 2 + 1
  · simp only [boundedSymbolSquareRoot, boundedSymbolRootQuotient, hs ξ hξ,
      Complex.zero_re, Real.sqrt_zero, zero_div, Complex.ofReal_zero, mul_zero]
  · have hxH : H / 2 + 1 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ := le_of_not_gt hξ
    have hax := haH.trans hxH
    have hxpos := ha.trans_le hax
    have hmark : Real.smoothTransition (frozenXSymbol ε ((d : ℝ) / 2) t ξ - H / 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith only [hxH])
    simp only [boundedSymbolSquareRoot, boundedSymbolRootQuotient, frozenRootSymbol,
      FrozenTrial.cutoffRoot_eq_sqrt ha hax, hmark,
      max_eq_right hax, mul_one, ← Complex.ofReal_mul]
    congr 1
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hxpos).ne']

def highXRootDefectConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R H : ℝ) (τ : ℝ≥0) : ℝ :=
  fixedProductMarkGain ε .highX H *
      fixedRetainedMarkedDefectConstant ε a ha δ T R .highX highXRootRetainedPowers τ +
    Real.sqrt (fixedProductMarkGain ε .highX H) *
      Real.sqrt (fixedRetainedMarkedDampedSquareConstant ε a ha δ T .highX
        (highXRootRetainedPowers.advance fixedLowXRootPowers) fixedLowXRootPowers)

theorem highXRootDefectConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    {δ T R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (H : ℝ) (τ : ℝ≥0) :
    0 ≤ highXRootDefectConstant ε a ha δ T R H τ :=
  add_nonneg (mul_nonneg (fixedProductMarkGain_pos ε .highX H).le
    (fixedRetainedMarkedDefectConstant_nonneg ε a ha hδ hR .highX highXRootRetainedPowers τ))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem fixedLowXDampedNumerator_highXRootWeight_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R H : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hH : 0 ≤ H) (haH : a ≤ H / 2 + 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (m : BoundedSymbol (Point d))
    (hs : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < H / 2 + 1 → m.symbol ξ = 0) :
    let P := positionProjection Ω
    let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
    let b := fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr
    let W := (boundedSymbolSquareRoot m).operator volume
    IsHilbertSchmidt ((A * P - P * b) * W) ∧
      hilbertSchmidtNorm ((A * P - P * b) * W) ≤
        (Real.sqrt m.bound / Real.sqrt a) * highXRootDefectConstant ε a ha δ T R H τ *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  dsimp only
  rw [highXRootRetainedSymbol_factor ε ha (hδ.trans_le hδt) hl r hr R H haH m hs,
    ← mul_assoc]
  have hm := fixedLowXDampedNumerator_markedDefect_control Ω hfinite hpos hd ε ha hδ hδt
    htT hl hl2 hR hp r hr .highX hH highXRootRetainedPowers τ hτ
  have hn := boundedSymbolRootQuotient_norm_le volume m
    (frozenXSymbol ε ((d : ℝ) / 2) t) (frozenXSymbol_continuous ε _ t).measurable ha
  refine ⟨hm.1.comp_right _, ?_⟩
  exact (hilbertSchmidtNorm_comp_right_le hm.1 _).trans
    ((mul_le_mul hn hm.2 (hilbertSchmidtNorm_nonneg _)
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq (by
        dsimp only [highXRootDefectConstant]; ring))

end HighDimensionalNeumannPolya
