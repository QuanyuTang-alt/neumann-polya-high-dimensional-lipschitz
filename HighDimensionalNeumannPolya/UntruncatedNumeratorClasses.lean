module

public import HighDimensionalNeumannPolya.UntruncatedDampingReplacement
public import HighDimensionalNeumannPolya.UntruncatedDefectControl
public import HighDimensionalNeumannPolya.ConvexReferenceDerivative
public import HighDimensionalNeumannPolya.WholeSpaceSelfAdjoint

/-!
Self-adjointness, Hilbert--Schmidt class and actual supported multiplier
data for the untruncated source operators. These facts use exact cutoff
identities rather than any assumed representation of the generator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem fixedLowXSquareNumerator_selfAdjoint (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    IsSelfAdjoint (fixedLowXSquareNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr) := by
  have hs := fixedProductLowXSymbol_selfAdjoint ε ha hδ hδt hl hR r hr
  have hQ : IsSelfAdjoint (fixedProductLowXSquareOperator Ω ε a ha t l R
      (hδ.trans_le hδt) hl r hr fixedLowXRootPowers fixedLowXRootPowers) := by
    rw [fixedProductLowXSquareOperator_eq_sandwich Ω ε ha hδ hδt hl hR r hr]
    exact (shellDoubleCommutator_selfAdjoint Ω _).conjugate_self (hs fixedLowXRootPowers)
  exact threeWeightNumerator_selfAdjoint (positionProjection_selfAdjoint Ω) (hs _) (hs _) (hs _) hQ

theorem fixedSquareNumerator_selfAdjoint (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    IsSelfAdjoint (fixedSquareNumerator Ω ε a ha t l ht hl r hr) := by
  let R := max 0 (frozenRadialUpperBound ε ((d : ℝ) / 2) t)
  rw [← fixedLowXSquareNumerator_eq_untruncated Ω ε ha ht le_rfl hl (le_max_left _ _) r hr
    (le_max_right _ _) (R := R)]
  exact fixedLowXSquareNumerator_selfAdjoint Ω ε ha ht le_rfl hl (le_max_left _ _) r hr

theorem fixedDampedNumerator_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0)
    {a δ T t l : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    IsHilbertSchmidt (fixedDampedNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ) := by
  let R := max 0 (frozenRadialUpperBound ε ((d : ℝ) / 2) t)
  have hR : 0 ≤ R := le_max_left _ _
  have h := convexDampedNumerator_isHilbertSchmidt Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR (le_rfl : (0 : ℝ) ≤ 0) (by norm_num) hp r hr τ hτ
  rw [(convexDampedNumerator_endpoints Ω ε ha hδ hδt hl hR r hr τ hτ).1,
    fixedLowXDampedNumerator_eq_untruncated Ω ε ha hδ hδt hl hR r hr τ hτ (le_max_right _ _)] at h
  exact h

theorem fixedReference_derivative_symbol_data {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf' : deriv f 0 = 0) (q : ℝ≥0)
    (hq : ∀ x, ‖deriv f x‖ ≤ q) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let b := fixedReference ε a ha t l ht hl r hr
    let F := cfc (fun z : ℂ => deriv f z.re) b
    ∃ m : BoundedSymbol (Point d), F = m.operator volume ∧ m.bound = q ∧
      (∀ ξ, (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ → m.symbol ξ = 0) ∧
      IsHilbertSchmidt (F * positionProjection Ω) := by
  let R := max 0 (frozenRadialUpperBound ε ((d : ℝ) / 2) t)
  have hR : 0 ≤ R := le_max_left _ _
  have h := convexReferenceDerivative_symbol_data hf hf' q hq Ω hfinite ε ha ht le_rfl hl hR
    (le_rfl : (0 : ℝ) ≤ 0) (by norm_num) r hr
  dsimp only at h
  rw [(convexReference_endpoints ε ha ht le_rfl hl hR r hr).1,
    fixedLowXReference_eq_untruncated ε ha ht le_rfl hl hR r hr (le_max_right _ _)] at h
  exact h

end HighDimensionalNeumannPolya
