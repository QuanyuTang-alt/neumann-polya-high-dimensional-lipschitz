module

public import HighDimensionalNeumannPolya.FiniteWordDescriptors

/-!
Literal compactly supported P and S_tau edges. Their products are
actual radial paths, and their coordinate commutators are the
previously estimated coordinate edges. No commutator estimate is
assumed in the definitions.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

structure SupportedRadialEdge where
  kind : RadialKernelKind
  left : CompactRadialProfile
  right : CompactRadialProfile

def SupportedRadialEdge.path (s : SupportedRadialEdge) : List RadialPathFactor :=
  match s.kind with
  | .position => [.multiplier s.left, .projection, .multiplier s.right]
  | .damped => [.damped s.left s.right]

def supportedRadialWordPath (as : List SupportedRadialEdge) : List RadialPathFactor :=
  as.flatMap SupportedRadialEdge.path

def SupportedRadialEdge.Enclosed (v t : ℝ) (s : SupportedRadialEdge) : Prop :=
  v + s.left.radius ≤ t ∧ v + s.right.radius ≤ t

def RadialKernelKind.squareKind : RadialKernelKind → RadialDisplacementKind
  | .position => .square
  | .damped => .dampedSquare

variable {d : ℕ}

def SupportedRadialEdge.operator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (s : SupportedRadialEdge) : FreeL2 d →L[ℂ] FreeL2 d :=
  (s.left.symbol v).operator volume * s.kind.operator Ω τ hτ *
    (s.right.symbol v).operator volume

def supportedRadialWordOperator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (as : List SupportedRadialEdge) : FreeL2 d →L[ℂ] FreeL2 d :=
  (as.map (SupportedRadialEdge.operator Ω v τ hτ)).prod

theorem SupportedRadialEdge.operator_eq_path (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (s : SupportedRadialEdge) :
    s.operator Ω v τ hτ = radialPathOperator Ω v τ hτ s.path := by
  cases hk : s.kind with
  | position =>
    simp only [operator, path, hk, RadialKernelKind.operator, radialPathOperator,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      RadialPathFactor.operator]
    exact mul_assoc _ _ _
  | damped =>
    simp only [operator, path, hk, RadialKernelKind.operator, radialPathOperator,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      RadialPathFactor.operator]
    rfl

theorem supportedRadialWordOperator_eq_path (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (as : List SupportedRadialEdge) :
    supportedRadialWordOperator Ω v τ hτ as =
      radialPathOperator Ω v τ hτ (supportedRadialWordPath as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change a.operator Ω v τ hτ * supportedRadialWordOperator Ω v τ hτ as = _
    rw [ih, a.operator_eq_path]
    exact (radialPathOperator_append Ω v hτ a.path (supportedRadialWordPath as)).symm

theorem SupportedRadialEdge.path_enclosed (s : SupportedRadialEdge) {v t : ℝ}
    (hs : s.Enclosed v t) : ∀ u ∈ s.path, u.Enclosed v t := by
  cases hk : s.kind <;>
    simp only [path, hk, List.mem_cons, List.not_mem_nil, or_false]
  · intro u hu
    rcases hu with rfl | rfl | rfl
    · exact hs.1
    · trivial
    · exact hs.2
  · intro u hu
    subst u
    exact hs

theorem supportedRadialWordPath_enclosed (as : List SupportedRadialEdge) {v t : ℝ}
    (hs : ∀ s ∈ as, s.Enclosed v t) :
    ∀ u ∈ supportedRadialWordPath as, u.Enclosed v t := by
  intro u hu
  obtain ⟨s, hs', hu⟩ := List.mem_flatMap.mp hu
  exact s.path_enclosed (hs s hs') u hu

theorem SupportedRadialEdge.isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : SupportedRadialEdge) {v t : ℝ}
    (hs : s.Enclosed v t) {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (s.operator Ω v τ hτ) := by
  cases hk : s.kind with
  | position =>
    simp only [operator, hk, RadialKernelKind.operator]
    exact frozenSupported_positionSandwich_isTraceClass Ω hfinite 0 t
      (s.left.symbol v) (s.right.symbol v)
      (s.left.symbol_frozenSupported (s.left.physical_supported hs.1))
      (s.right.symbol_frozenSupported (s.right.physical_supported hs.2))
  | damped =>
    simp only [operator, hk, RadialKernelKind.operator]
    exact (radialDampedOperator_trace_zero Ω hfinite s.left s.right hs.1 hs.2 hτ).1

theorem SupportedRadialEdge.symbol_commutator (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (s : SupportedRadialEdge) (m : BoundedSymbol (Point d)) :
    innerWordCommutator (m.operator volume) (s.operator Ω v τ hτ) =
      (s.left.symbol v).operator volume * multiplierCommutator m (s.kind.operator Ω τ hτ) *
        (s.right.symbol v).operator volume := by
  change multiplierCommutator _ _ = _
  rw [operator, ← multiplierCommutator_sandwich]

theorem SupportedRadialEdge.coordinate_commutator (Ω : Opens (Point d)) (v t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (s : SupportedRadialEdge) (i : Fin d) :
    innerWordCommutator
      ((shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) i).operator volume)
      (s.operator Ω v τ hτ) =
        radialCoordinateEdge s.kind Ω v t s.left s.right τ hτ i := by
  exact s.symbol_commutator Ω v hτ _

theorem SupportedRadialEdge.double_commutator (Ω : Opens (Point d)) (v t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (s : SupportedRadialEdge) :
    momentumDoubleCommutator (supportedMomentumShellTime (d := d) 0 t)
      (s.operator Ω v τ hτ) =
        s.kind.squareKind.operator Ω v t s.left s.right τ hτ := by
  rw [operator, ← momentumDoubleCommutator_sandwich]
  cases s.kind <;> rfl

end HighDimensionalNeumannPolya
