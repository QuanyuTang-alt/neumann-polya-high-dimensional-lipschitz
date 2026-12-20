module

public import HighDimensionalNeumannPolya.UniformInverseRoot
public import HighDimensionalNeumannPolya.OriginalAnalyticMultipliers
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Both original continued denominator families on a fixed compact
frequency set. Their inverse roots are differentiated in supremum norm
and as genuine L² multipliers, using the original pointwise bounds.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction NNReal

namespace HighDimensionalNeumannPolya

variable {α : Type*} [TopologicalSpace α] [CompactSpace α]

def compactComplexReal (f : α → ℝ) (hf : Continuous f) : α →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf⟩

def compactOrdinaryPolynomial (Y v m : α →ᵇ ℂ) (l : ℝ) (z : ℂ) : α →ᵇ ℂ :=
  (Y + (2 * z) • v + (z ^ 2) • (1 : α →ᵇ ℂ)) ^ 2 + (l : ℂ) • m

omit [CompactSpace α] in
theorem differentiable_compactOrdinaryPolynomial (Y v m : α →ᵇ ℂ) (l : ℝ) :
    Differentiable ℂ (compactOrdinaryPolynomial Y v m l) := by
  unfold compactOrdinaryPolynomial
  fun_prop

def compactCentralPolynomial (Y m : α →ᵇ ℂ) (z : ℂ) : α →ᵇ ℂ :=
  Y ^ 2 + z • m

omit [CompactSpace α] in
theorem differentiable_compactCentralPolynomial (Y m : α →ᵇ ℂ) :
    Differentiable ℂ (compactCentralPolynomial Y m) := by
  unfold compactCentralPolynomial
  fun_prop

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} (s : Set (Point d)) [CompactSpace s]

def compactFrozenY (ε : ℝ≥0) (t : ℝ) (r : Point d) : s →ᵇ ℂ :=
  compactComplexReal (fun ξ : s => frozenDSymbol ε t r ξ)
    ((frozenDSymbol_continuous ε t r).comp continuous_subtype_val)

def compactActiveMomentum (r : Point d) (j : Fin d) (σ : ℝ) : s →ᵇ ℂ :=
  compactComplexReal (fun ξ : s => σ * (physicalMomentum ξ j + r j)) (by
    unfold physicalMomentum
    fun_prop)

def compactCentralCutoff : s →ᵇ ℂ :=
  compactComplexReal
    (fun ξ : s => physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum (ξ : Point d)))
    ((contDiff_physicalCentralCutoff ((d : ℝ) / 2)).continuous.comp (show
      Continuous (fun ξ : s => physicalMomentum (ξ : Point d)) from by
      unfold physicalMomentum
      fun_prop))

def compactOriginalOrdinary (ε : ℝ≥0) (t l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ) :
    ℂ → s →ᵇ ℂ :=
  compactOrdinaryPolynomial (compactFrozenY s ε t r)
    (compactActiveMomentum s r j σ) (compactCentralCutoff s) l

def compactOriginalCentral (ε : ℝ≥0) (t : ℝ) (r : Point d) : ℂ → s →ᵇ ℂ :=
  compactCentralPolynomial (compactFrozenY s ε t r) (compactCentralCutoff s)

theorem compactOriginalOrdinary_apply (ε : ℝ≥0) (t l : ℝ) (r : Point d)
    (j : Fin d) (σ : ℝ) (z : ℂ) (ξ : s) :
    compactOriginalOrdinary s ε t l r j σ z ξ =
      ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ z := by
  change (((frozenDSymbol ε t r ξ : ℂ) +
    (2 * z) * (σ * (physicalMomentum (ξ : Point d) j + r j) : ℝ) + z ^ 2 * 1) ^ 2 +
      (l : ℂ) * (physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum (ξ : Point d)) : ℝ)) =
    ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ z
  unfold ordinaryFrozenDenominatorPolynomial ordinaryDenominatorPolynomial
  push_cast
  ring

theorem compactOriginalCentral_apply (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (z : ℂ) (ξ : s) :
    compactOriginalCentral s ε t r z ξ =
      centralFrozenDenominatorPolynomial ε t r ξ z := by
  change ((frozenDSymbol ε t r ξ : ℂ) ^ 2 +
    z * (physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum (ξ : Point d)) : ℝ)) =
      centralFrozenDenominatorPolynomial ε t r ξ z
  unfold centralFrozenDenominatorPolynomial centralDenominatorPolynomial
  push_cast
  rfl

theorem compactOriginalOrdinary_re_lower (ε : ℝ≥0)
    {δ t l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) :
    ∀ ξ : s, (δ / 2) ^ 2 ≤
      (compactOriginalOrdinary s ε t l r j σ (Complex.I * u) ξ).re := by
  intro ξ
  rw [compactOriginalOrdinary_apply]
  have h := (ordinaryFrozenDenominator_upper_bounds ε hδ hδt hl hε hεδ
    r ξ hr j hσ hu huε).1
  have hY := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
  nlinarith only [h, hY, hδ]

theorem compactOriginalCentral_re_lower (ε : ℝ≥0)
    {δ t a : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (ha : 0 ≤ a)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (u : ℝ) :
    ∀ ξ : s, δ ^ 2 ≤
      (compactOriginalCentral s ε t r ((a : ℂ) + Complex.I * u) ξ).re := by
  intro ξ
  rw [compactOriginalCentral_apply]
  have h := centralFrozenDenominator_upper_re_lower ε t r ξ ha u
  have hY := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
  nlinarith only [h, hY, hδ]

theorem ordinary_compactInverseRoot_differentiable (ε : ℝ≥0)
    {δ t l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) :
    DifferentiableAt ℂ (fun z =>
      uniformInversePrincipalRoot (compactOriginalOrdinary s ε t l r j σ z)) (Complex.I * u) :=
  differentiableAt_uniformInversePrincipalRoot_comp _
    ((differentiable_compactOrdinaryPolynomial _ _ _ _).differentiableAt)
    (by linarith : 0 < δ / 2)
    (compactOriginalOrdinary_re_lower s ε hδ hδt hl hε hεδ r hr j hσ hu huε)

theorem central_compactInverseRoot_differentiable (ε : ℝ≥0)
    {δ t a : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (ha : 0 ≤ a)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (u : ℝ) :
    DifferentiableAt ℂ (fun z =>
      uniformInversePrincipalRoot (compactOriginalCentral s ε t r z))
        ((a : ℂ) + Complex.I * u) :=
  differentiableAt_uniformInversePrincipalRoot_comp _
    ((differentiable_compactCentralPolynomial _ _).differentiableAt) hδ
    (compactOriginalCentral_re_lower s ε hδ hδt ha r hr u)

end HighDimensionalNeumannPolya
