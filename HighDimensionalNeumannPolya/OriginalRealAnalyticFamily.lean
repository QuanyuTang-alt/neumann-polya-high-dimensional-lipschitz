module

public import HighDimensionalNeumannPolya.UniformInverseRootAnalytic
public import HighDimensionalNeumannPolya.OriginalSignedAnalyticFamily

/-!
The actual original operator families are analytic in a neighborhood of
each real parameter whose compact continued denominator has positive real
part. In the central family the original lower bounds discharge this
condition for every nonnegative real parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinaryLocalizedAnalyticFamily_analyticAt (ε : ℝ≥0) (t l : ℝ)
    (r : Point d) (j : Fin d) (σ : ℝ) (b : BoundedSymbol (Point d))
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hreal : ∀ ξ : originalAnalyticFrequencySet (d := d) ε t, δ ^ 2 ≤
      (ordinaryFrozenDenominatorPolynomial ε t l r (ξ : Point d) j σ z).re) :
    AnalyticAt ℂ (ordinaryLocalizedAnalyticFamily ε t l r j σ b) z := by
  have h := analyticAt_uniformInversePrincipalRoot_comp
    (compactOriginalOrdinary (originalAnalyticFrequencySet ε t) ε t l r j σ)
    (differentiable_compactOrdinaryPolynomial _ _ _ _) hδ
    (fun ξ => by rw [compactOriginalOrdinary_apply]; exact hreal ξ)
  exact (localizedCompactMultiplier volume (originalAnalyticFrequencySet ε t)
    (measurableSet_originalAnalyticFrequencySet ε t) b).analyticAt _
    |>.comp (f := fun w => uniformInversePrincipalRoot
      (compactOriginalOrdinary (originalAnalyticFrequencySet ε t) ε t l r j σ w)) h

theorem centralLocalizedAnalyticFamily_analyticAt (ε : ℝ≥0) (t : ℝ)
    (r : Point d) (b : BoundedSymbol (Point d)) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ)
    (hreal : ∀ ξ : originalAnalyticFrequencySet (d := d) ε t, δ ^ 2 ≤
      (centralFrozenDenominatorPolynomial ε t r (ξ : Point d) z).re) :
    AnalyticAt ℂ (centralLocalizedAnalyticFamily ε t r b) z := by
  have h := analyticAt_uniformInversePrincipalRoot_comp
    (compactOriginalCentral (originalAnalyticFrequencySet ε t) ε t r)
    (differentiable_compactCentralPolynomial _ _) hδ
    (fun ξ => by rw [compactOriginalCentral_apply]; exact hreal ξ)
  exact (localizedCompactMultiplier volume (originalAnalyticFrequencySet ε t)
    (measurableSet_originalAnalyticFrequencySet ε t) b).analyticAt _
    |>.comp (f := fun w => uniformInversePrincipalRoot
      (compactOriginalCentral (originalAnalyticFrequencySet ε t) ε t r w)) h

theorem ordinarySignedAnalyticFamily_operator_analyticAt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (l : ℝ)
    (r : Point d) (j : Fin d) (σ : ℝ) (b : BoundedSymbol (Point d))
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hreal : ∀ ξ : originalAnalyticFrequencySet (d := d) ε t, δ ^ 2 ≤
      (ordinaryFrozenDenominatorPolynomial ε t l r (ξ : Point d) j σ z).re) :
    AnalyticAt ℂ (fun w =>
      (ordinarySignedAnalyticFamily Ω hfinite ε ha ht l r j σ b w).operator) z := by
  have h := ordinaryLocalizedAnalyticFamily_analyticAt ε t l r j σ b hδ hreal
  simp only [ordinarySignedAnalyticFamily, TraceOperator.localizedSandwich_operator]
  convert (h.mul (analyticAt_const
    (v := (originalSignedTraceNumerator Ω hfinite ε ha ht).operator))).mul h using 1

theorem centralSignedAnalyticFamily_operator_analyticAt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t s : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) :
    AnalyticAt ℂ (fun w => (centralSignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) r b w).operator) (s : ℂ) := by
  have h := centralLocalizedAnalyticFamily_analyticAt ε t r b hδ
    (by
      intro ξ
      have hh := compactOriginalCentral_re_lower (originalAnalyticFrequencySet ε t)
        ε hδ hδt hs r hr 0 ξ
      simpa only [Complex.ofReal_zero, mul_zero, add_zero,
        compactOriginalCentral_apply] using hh)
  simp only [centralSignedAnalyticFamily, TraceOperator.localizedSandwich_operator]
  convert (h.mul (analyticAt_const
    (v := (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt)).operator))).mul h
    using 1

end HighDimensionalNeumannPolya
