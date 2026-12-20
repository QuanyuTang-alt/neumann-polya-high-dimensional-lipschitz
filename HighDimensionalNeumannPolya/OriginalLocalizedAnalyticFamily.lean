module

public import HighDimensionalNeumannPolya.CompactMultiplierExtension
public import HighDimensionalNeumannPolya.AngularIdentityComplement
public import HighDimensionalNeumannPolya.ComplexTraceDifferentiation

/-!
The original localized inverse-root families on the full frequency L²
space. Their analytic models agree with the original upper-strip
multipliers and are differentiable in operator norm. Sandwiching a
fixed nuclear numerator on both sides gives nuclear differentiability.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def originalAnalyticFrequencySet (ε : ℝ≥0) (t : ℝ) : Set (Point d) :=
  Metric.closedBall 0 (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ)

instance originalAnalyticFrequencySet_compactSpace (ε : ℝ≥0) (t : ℝ) :
    CompactSpace (originalAnalyticFrequencySet (d := d) ε t) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Point d)
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ))

theorem measurableSet_originalAnalyticFrequencySet (ε : ℝ≥0) (t : ℝ) :
    MeasurableSet (originalAnalyticFrequencySet (d := d) ε t) :=
  Metric.isClosed_closedBall.measurableSet

theorem originalAnalyticFrequencySet_zero (ε : ℝ≥0) (t : ℝ)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    ∀ ξ ∉ originalAnalyticFrequencySet ε t, b.symbol ξ = 0 := by
  intro ξ hξ
  apply hb
  apply (frozenXSymbol_neg_outside ε ((d : ℝ) / 2) t ξ _).le
  simpa only [originalAnalyticFrequencySet, Metric.mem_closedBall, dist_zero_right,
    not_le] using hξ

def ordinaryLocalizedAnalyticFamily (ε : ℝ≥0) (t l : ℝ) (r : Point d)
    (j : Fin d) (σ : ℝ) (b : BoundedSymbol (Point d)) (z : ℂ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  localizedCompactMultiplier volume (originalAnalyticFrequencySet ε t)
    (measurableSet_originalAnalyticFrequencySet ε t) b
    (uniformInversePrincipalRoot
      (compactOriginalOrdinary (originalAnalyticFrequencySet ε t) ε t l r j σ z))

def centralLocalizedAnalyticFamily (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (b : BoundedSymbol (Point d)) (z : ℂ) : FreeL2 d →L[ℂ] FreeL2 d :=
  localizedCompactMultiplier volume (originalAnalyticFrequencySet ε t)
    (measurableSet_originalAnalyticFrequencySet ε t) b
    (uniformInversePrincipalRoot
      (compactOriginalCentral (originalAnalyticFrequencySet ε t) ε t r z))

theorem ordinaryLocalizedAnalyticFamily_differentiable (ε : ℝ≥0)
    {δ t l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d)) :
    DifferentiableAt ℂ (ordinaryLocalizedAnalyticFamily ε t l r j σ b) (Complex.I * u) :=
  differentiableAt_localizedCompactMultiplier _ _ _ b _
    (ordinary_compactInverseRoot_differentiable _ ε hδ hδt hl hε hεδ r hr j hσ hu huε)

theorem centralLocalizedAnalyticFamily_differentiable (ε : ℝ≥0)
    {δ t a : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (ha : 0 ≤ a)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ) :
    DifferentiableAt ℂ (centralLocalizedAnalyticFamily ε t r b)
      ((a : ℂ) + Complex.I * u) :=
  differentiableAt_localizedCompactMultiplier _ _ _ b _
    (central_compactInverseRoot_differentiable _ ε hδ hδt ha r hr u)

theorem ordinaryLocalizedAnalyticFamily_eq (ε : ℝ≥0)
    {δ t l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    ordinaryLocalizedAnalyticFamily ε t l r j σ b (Complex.I * u) =
      b.operator volume *
        (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hu huε).operator volume := by
  apply localizedCompactMultiplier_eq _ _ _ b _ _
    (originalAnalyticFrequencySet_zero ε t b hb)
  intro ξ
  rw [(uniformPrincipalRoot_inverse _ (by linarith : 0 < δ / 2)
    (compactOriginalOrdinary_re_lower _ ε hδ hδt hl hε hεδ r hr j hσ hu huε)).2 ξ,
    compactOriginalOrdinary_apply]
  rfl

theorem centralLocalizedAnalyticFamily_eq (ε : ℝ≥0)
    {δ t a : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (ha : 0 ≤ a)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ)
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    centralLocalizedAnalyticFamily ε t r b ((a : ℂ) + Complex.I * u) =
      b.operator volume * (centralUpperInverseRootSymbol ε hδ hδt ha r hr u).operator volume := by
  apply localizedCompactMultiplier_eq _ _ _ b _ _
    (originalAnalyticFrequencySet_zero ε t b hb)
  intro ξ
  rw [(uniformPrincipalRoot_inverse _ hδ
    (compactOriginalCentral_re_lower _ ε hδ hδt ha r hr u)).2 ξ,
    compactOriginalCentral_apply]
  rfl

theorem ordinaryLocalizedAnalyticFamily_nuclear (ε : ℝ≥0)
    {δ t l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d)) (Q : TraceOperator (FreeL2 d) (FreeL2 d)) :
    DifferentiableAt ℂ (fun z => TraceOperator.localizedSandwich Q
      (ordinaryLocalizedAnalyticFamily ε t l r j σ b z)
      (ordinaryLocalizedAnalyticFamily ε t l r j σ b z)) (Complex.I * u) := by
  have h := ordinaryLocalizedAnalyticFamily_differentiable ε hδ hδt hl hε hεδ
    r hr j hσ hu huε b
  exact (TraceOperator.hasComplexDerivAt_localizedSandwich Q h.hasDerivAt h.hasDerivAt).differentiableAt

theorem centralLocalizedAnalyticFamily_nuclear (ε : ℝ≥0)
    {δ t a : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (ha : 0 ≤ a)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d)) (u : ℝ) (Q : TraceOperator (FreeL2 d) (FreeL2 d)) :
    DifferentiableAt ℂ (fun z => TraceOperator.localizedSandwich Q
      (centralLocalizedAnalyticFamily ε t r b z)
      (centralLocalizedAnalyticFamily ε t r b z)) ((a : ℂ) + Complex.I * u) := by
  have h := centralLocalizedAnalyticFamily_differentiable ε hδ hδt ha r hr b u
  exact (TraceOperator.hasComplexDerivAt_localizedSandwich Q h.hasDerivAt h.hasDerivAt).differentiableAt

end HighDimensionalNeumannPolya
