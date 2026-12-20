module

public import HighDimensionalNeumannPolya.LowXDampedComparison
public import HighDimensionalNeumannPolya.FixedRetainedMarkedProfiles

/-!
The literal retained cutoff is a contraction multiplier. Factoring it
from the right endpoint preserves the marked damped Hilbert--Schmidt
estimate, without using the norm of the undamped position operator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def lowXCutoffSymbol (ε : ℝ≥0) (t R : ℝ) : BoundedSymbol (Point d) where
  symbol ξ := (physicalRealSymbol
    (fun y => 1 - physicalHighMark (physicalXSymbol ε ((d : ℝ) / 2) t) R y) ξ : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (contDiff_physicalRealSymbol (contDiff_const.sub
      (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) R))).continuous.measurable
  bound := 1
  norm_le ξ := by
    change ‖((1 - Real.smoothTransition
      (physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) - R) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    exact sub_le_self _ (Real.smoothTransition.nonneg _)

theorem norm_lowXCutoffSymbol_operator_le (ε : ℝ≥0) (t R : ℝ) :
    ‖(lowXCutoffSymbol (d := d) ε t R).operator volume‖ ≤ 1 :=
  (lowXCutoffSymbol ε t R).norm_operator_le volume

theorem fixedProductLowXSymbol_factor (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductPowers) :
    (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z).operator volume =
      (fixedProductWordSymbol ε a ha t l (hδ.trans_le hδt) hl r hr z).operator volume *
        (lowXCutoffSymbol ε t R).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (physicalLowXCutoff ε t R
    (physicalFixedProduct ε a t l r z.m z.n z.j) (physicalMomentum ξ) : ℂ) =
      (physicalFixedProduct ε a t l r z.m z.n z.j (physicalMomentum ξ) : ℂ) *
        ((1 - physicalHighMark (physicalXSymbol ε ((d : ℝ) / 2) t) R
          (physicalMomentum ξ) : ℝ) : ℂ)
  exact Complex.ofReal_mul _ _

theorem fixedProductMarkedRetainedSymbol_left_lowXDamped
    (Ω : Opens (Point d)) (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) (H : ℝ) (z : FixedProductRetainedPowers)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
        R k H z).operator volume *
        fixedProductLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr v w τ hτ =
      fixedRetainedMarkedDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
        R k H (z.advance v) w τ hτ * (lowXCutoffSymbol ε t R).operator volume := by
  rw [fixedProductLowXDampedOperator,
    ← mul_assoc, ← mul_assoc,
    fixedProductMarkedRetainedSymbol_mul_low_operator,
    fixedProductLowXSymbol_factor ε ha hδ hδt hl hR r hr w]
  simp only [fixedRetainedMarkedDampedOperator, supportedProfileOperator,
    supportedDampedOperator, ← ContinuousLinearMap.mul_def, mul_assoc]
  rfl

theorem fixedProductMarkedRetained_lowXDamped_hilbertSchmidt_bound
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : FixedProductRetainedPowers)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let M := (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
      R k H z).operator volume
    let L := fixedProductLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr v w τ hτ
    IsHilbertSchmidt (M * L) ∧ hilbertSchmidtNorm (M * L) ≤
      Real.sqrt (fixedProductMarkGain ε k H) *
        Real.sqrt (fixedRetainedMarkedDampedSquareConstant ε a ha δ T k (z.advance v) w) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  dsimp only
  rw [fixedProductMarkedRetainedSymbol_left_lowXDamped Ω ε ha hδ hδt hl hR r hr k H z v w τ hτ]
  have hs := fixedRetainedMarkedDamped_hilbertSchmidt_bound Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hp r hr R k hH (z.advance v) w τ hτ
  exact ⟨hs.1.comp_right _, (hilbertSchmidtNorm_mul_contraction_right hs.1
    (norm_lowXCutoffSymbol_operator_le ε t R)).trans hs.2⟩

end HighDimensionalNeumannPolya
