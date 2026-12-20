module

public import HighDimensionalNeumannPolya.OriginalRealAnalyticFamily
public import HighDimensionalNeumannPolya.OriginalScalarBoundary
public import Mathlib.Topology.Order.Compact

/-!
The ordinary quantum family is analytic across every real parameter in
the actual active interval. Compactness turns the already proved literal
real-denominator positivity into a uniform square lower bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace HighDimensionalNeumannPolya

theorem compactPositiveReal_exists_square_lower {α : Type*} [TopologicalSpace α]
    [CompactSpace α] (f : α →ᵇ ℂ) (hpos : ∀ x, 0 < (f x).re) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ^ 2 ≤ (f x).re := by
  obtain ⟨c, hc, hbound⟩ := isCompact_univ.exists_forall_le'
    (Complex.continuous_re.comp f.continuous).continuousOn (fun x _ => hpos x)
  refine ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, fun x => ?_⟩
  rw [Real.sq_sqrt hc.le]
  exact hbound x (mem_univ x)

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinaryLocalizedAnalyticFamily_real_analyticAt
    (ε : ℝ≥0) {δ t l s σ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d)) :
    AnalyticAt ℂ (ordinaryLocalizedAnalyticFamily ε t l r j σ b) (s : ℂ) := by
  let f := compactOriginalOrdinary (originalAnalyticFrequencySet ε t) ε t l r j σ (s : ℂ)
  have hpos (ξ : originalAnalyticFrequencySet (d := d) ε t) : 0 < (f ξ).re := by
    dsimp only [f]
    rw [compactOriginalOrdinary_apply, ordinaryFrozenDenominatorPolynomial,
      ordinaryDenominatorPolynomial_real, Complex.ofReal_re]
    exact add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (ordinaryFrozen_real_linear_pos ε hδ hδt hε hεδ r ξ hr j hσ hs))
      (mul_nonneg hl (FrozenTrial.centralCutoff_nonneg _))
  obtain ⟨η, hη, hbound⟩ := compactPositiveReal_exists_square_lower f hpos
  apply ordinaryLocalizedAnalyticFamily_analyticAt ε t l r j σ b hη
  intro ξ
  simpa only [f, compactOriginalOrdinary_apply] using hbound ξ

theorem ordinarySignedAnalyticFamily_operator_real_analyticAt
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t l s σ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d)) :
    AnalyticAt ℂ (fun w => (ordinarySignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ b w).operator) (s : ℂ) := by
  have h := ordinaryLocalizedAnalyticFamily_real_analyticAt ε hδ hδt hl hε hεδ
    r hr j hσ hs b
  simp only [ordinarySignedAnalyticFamily, TraceOperator.localizedSandwich_operator]
  convert (h.mul (analyticAt_const
    (v := (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt)).operator))).mul h
    using 1

end HighDimensionalNeumannPolya
