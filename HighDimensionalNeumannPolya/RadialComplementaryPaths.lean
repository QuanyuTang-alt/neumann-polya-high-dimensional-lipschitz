module

public import HighDimensionalNeumannPolya.RadialProjectionPaths

/-!
Every actual finite radial complementary path, with no alternation
restriction. A first damped factor gives two Hilbert--Schmidt factors;
if none occurs, the literal projection-path reduction applies.
The resulting constants depend only on the finite profiles, the retained
band and damping, and not on the dimension or the domain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def RadialPathFactor.Enclosed (v t : ℝ) : RadialPathFactor → Prop
  | .multiplier u => v + u.radius ≤ t
  | .projection => True
  | .damped z w => v + z.radius ≤ t ∧ v + w.radius ≤ t

def radialPathProjectionPart : List RadialPathFactor → List RadialProjectionPathFactor
  | [] => []
  | .multiplier u :: us => .multiplier u :: radialPathProjectionPart us
  | .projection :: us => .projection :: radialPathProjectionPart us
  | .damped _ _ :: us => radialPathProjectionPart us

structure RadialDampedPathSplit where
  before : List RadialPathFactor
  left : CompactRadialProfile
  right : CompactRadialProfile
  after : List RadialPathFactor

def radialPathFirstDamped : List RadialPathFactor → Option RadialDampedPathSplit
  | [] => none
  | .damped z w :: us => some ⟨[], z, w, us⟩
  | u :: us => (radialPathFirstDamped us).map (fun s => {s with before := u :: s.before})

theorem radialPathFirstDamped_spec (us : List RadialPathFactor) (s : RadialDampedPathSplit)
    (hs : radialPathFirstDamped us = some s) :
    us = s.before ++ .damped s.left s.right :: s.after := by
  induction us generalizing s with
  | nil => contradiction
  | cons u us ih =>
    cases u with
    | damped z w =>
      have he : (⟨[], z, w, us⟩ : RadialDampedPathSplit) = s := Option.some.inj hs
      subst s
      rfl
    | multiplier u =>
      change (radialPathFirstDamped us).map
        (fun s => {s with before := .multiplier u :: s.before}) = some s at hs
      cases ht : radialPathFirstDamped us with
      | none => simp only [ht, Option.map_none] at hs; contradiction
      | some s' =>
        rw [ht, Option.map_some] at hs
        have he := Option.some.inj hs
        subst s
        exact congrArg (List.cons (.multiplier u)) (ih s' ht)
    | projection =>
      change (radialPathFirstDamped us).map
        (fun s => {s with before := .projection :: s.before}) = some s at hs
      cases ht : radialPathFirstDamped us with
      | none => simp only [ht, Option.map_none] at hs; contradiction
      | some s' =>
        rw [ht, Option.map_some] at hs
        have he := Option.some.inj hs
        subst s
        exact congrArg (List.cons .projection) (ih s' ht)

variable {d : ℕ}

theorem radialPathOperator_append (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (us vs : List RadialPathFactor) :
    radialPathOperator Ω v τ hτ (us ++ vs) =
      radialPathOperator Ω v τ hτ us * radialPathOperator Ω v τ hτ vs := by
  simp only [radialPathOperator, List.map_append, List.prod_append]

theorem radialPathOperator_firstDamped (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (us : List RadialPathFactor) (s : RadialDampedPathSplit)
    (hs : radialPathFirstDamped us = some s) :
    radialPathOperator Ω v τ hτ us =
      radialPathOperator Ω v τ hτ s.before * radialDampedOperator Ω v s.left s.right τ hτ *
        radialPathOperator Ω v τ hτ s.after := by
  rw [radialPathFirstDamped_spec us s hs, radialPathOperator_append]
  change _ * (_ * _) = _
  exact (mul_assoc _ _ _).symm

theorem radialPathOperator_noDamped (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (us : List RadialPathFactor)
    (hs : radialPathFirstDamped us = none) :
    radialPathOperator Ω v τ hτ us =
      radialPathOperator Ω v τ hτ
        ((radialPathProjectionPart us).map RadialProjectionPathFactor.toRadial) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | damped z w => contradiction
    | multiplier u =>
      have ht : radialPathFirstDamped us = none := by
        cases he : radialPathFirstDamped us with
        | none => rfl
        | some s =>
          simp only [radialPathFirstDamped, he, Option.map_some] at hs
          contradiction
      exact congrArg (fun X => (u.symbol v).operator volume * X) (ih ht)
    | projection =>
      have ht : radialPathFirstDamped us = none := by
        cases he : radialPathFirstDamped us with
        | none => rfl
        | some s =>
          simp only [radialPathFirstDamped, he, Option.map_some] at hs
          contradiction
      exact congrArg (fun X => positionProjection Ω * X) (ih ht)

theorem radialPathProjectionPart_enclosed (us : List RadialPathFactor) {v t : ℝ}
    (hs : ∀ u ∈ us, u.Enclosed v t) :
    ∀ u ∈ radialProjectionPathProfiles (radialPathProjectionPart us), v + u.radius ≤ t := by
  induction us with
  | nil =>
    intro u hu
    exact False.elim (List.not_mem_nil hu)
  | cons u us ih =>
    have ht := ih (fun w hw => hs w (by simp only [List.mem_cons, hw, or_true]))
    cases u with
    | multiplier u =>
      intro w hw
      change w ∈ u :: radialProjectionPathProfiles (radialPathProjectionPart us) at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hs (.multiplier w) (by simp only [List.mem_cons, true_or])
      · exact ht w hw
    | projection => exact ht
    | damped z w => exact ht

inductive RadialDisplacementKind
  | damped
  | square
  | dampedSquare

def RadialDisplacementKind.operator (Ω : Opens (Point d)) (v t : ℝ)
    (z w : CompactRadialProfile) (τ : ℝ≥0) (hτ : 0 < τ) :
    RadialDisplacementKind → FreeL2 d →L[ℂ] FreeL2 d
  | .damped => radialDampedOperator Ω v z w τ hτ
  | .square => radialSquareOperator Ω v t z w
  | .dampedSquare => radialDampedSquareOperator Ω v t z w τ hτ

def RadialDisplacementKind.squareConstant (T : ℝ) (z w : CompactRadialProfile) :
    RadialDisplacementKind → ℝ
  | .damped => radialDampedSquareConstant T z w
  | .square => radialDampedSquareConstant T z w
  | .dampedSquare => radialDampedSquareInsertionConstant T z w

def RadialDisplacementKind.singleConstant (T : ℝ) (z w : CompactRadialProfile) :
    RadialDisplacementKind → ℝ
  | .damped => radialDampedSingleConstant T z w
  | .square => radialDampedSingleConstant T z w
  | .dampedSquare => radialDampedSquareSingleConstant T z w

theorem RadialDisplacementKind.singleConstant_nonneg (kind : RadialDisplacementKind)
    (T : ℝ) (z w : CompactRadialProfile) : 0 ≤ kind.singleConstant T z w := by
  cases kind with
  | damped => exact radialDampedSingleConstant_nonneg T z w
  | square => exact radialDampedSingleConstant_nonneg T z w
  | dampedSquare =>
    exact mul_nonneg (mul_nonneg (mul_nonneg z.bound.coe_nonneg w.bound.coe_nonneg)
      (frozenOverlapMassBound_nonneg _ _ _)) (displacementGaussianHeatConstant_pos _ _).le

theorem RadialDisplacementKind.projectionPath_trace_le (kind : RadialDisplacementKind)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (us : List RadialProjectionPathFactor) (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hs : ∀ u ∈ radialProjectionPathProfiles us, v + u.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let ps := radialProjectionPathProfiles us
    let Q := kind.operator Ω v t z w τ hτ
    IsTraceClass (Q * radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial)) ∧
      ‖operatorTrace (Q * radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial))‖ ≤
        (Real.sqrt (kind.squareConstant T z w) * radialCommutatorBudget T ps +
          kind.singleConstant T (CompactRadialProfile.withEndpoint ps z) w) *
            relativeHeatMass Ω hfinite := by
  cases kind with
  | damped => exact radialDamped_projectionPath_trace_le Ω hfinite hpos hd us z w hz hw hs ht htT hp hτ
  | square => exact radialSquare_projectionPath_trace_le Ω hfinite hpos hd us z w hz hw hs ht htT hp hτ
  | dampedSquare =>
    exact radialDampedSquare_projectionPath_trace_le Ω hfinite hpos hd us z w hz hw hs ht htT hp hτ

theorem RadialDisplacementKind.supportedPath_trace_le (kind : RadialDisplacementKind)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (z w x y : CompactRadialProfile) (us vs : List RadialPathFactor) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hx : v + x.radius ≤ t) (hy : v + y.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let Q := kind.operator Ω v t z w τ hτ
    let S := radialDampedOperator Ω v x y τ hτ
    let Y := radialPathOperator Ω v τ hτ us
    let Z := radialPathOperator Ω v τ hτ vs
    IsTraceClass (Q * Y * S * Z) ∧
      ‖operatorTrace (Q * Y * S * Z)‖ ≤
        radialPathBudget τ us * radialPathBudget τ vs *
          Real.sqrt (kind.squareConstant T z w) *
            Real.sqrt (radialDampedSquareConstant T x y) * relativeHeatMass Ω hfinite := by
  cases kind with
  | damped => exact two_radialDamped_factors_trace_le Ω hfinite hpos hd z w x y us vs hz hw hx hy ht htT hp hτ
  | square => exact radialSquare_supportedPath_trace_le Ω hfinite hpos hd z w x y us vs hz hw hx hy ht htT hp hτ
  | dampedSquare =>
    exact radialDampedSquare_supportedPath_trace_le Ω hfinite hpos hd z w x y us vs hz hw hx hy ht htT hp hτ

def radialComplementaryPathConstant (kind : RadialDisplacementKind) (T : ℝ) (τ : ℝ≥0)
    (z w : CompactRadialProfile) (us : List RadialPathFactor) : ℝ :=
  match radialPathFirstDamped us with
  | none =>
    let ps := radialProjectionPathProfiles (radialPathProjectionPart us)
    Real.sqrt (kind.squareConstant T z w) * radialCommutatorBudget T ps +
      kind.singleConstant T (CompactRadialProfile.withEndpoint ps z) w
  | some s =>
    radialPathBudget τ s.before * radialPathBudget τ s.after *
      Real.sqrt (kind.squareConstant T z w) * Real.sqrt (radialDampedSquareConstant T s.left s.right)

theorem radialComplementaryPathConstant_nonneg (kind : RadialDisplacementKind)
    (T : ℝ) (τ : ℝ≥0) (z w : CompactRadialProfile) (us : List RadialPathFactor) :
    0 ≤ radialComplementaryPathConstant kind T τ z w us := by
  unfold radialComplementaryPathConstant
  cases radialPathFirstDamped us with
  | none =>
    have hc : 0 ≤ radialCommutatorBudget T
        (radialProjectionPathProfiles (radialPathProjectionPart us)) := by
      rw [← (radialProjectionPath_budgets (d := 0) T 0 (radialPathProjectionPart us)).2]
      exact projectionPathCommutatorBudget_nonneg _
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc) (kind.singleConstant_nonneg _ _ _)
  | some s =>
    exact mul_nonneg (mul_nonneg (mul_nonneg (radialPathBudget_nonneg τ s.before)
      (radialPathBudget_nonneg τ s.after)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem radialDisplacement_complementaryPath_trace_le (kind : RadialDisplacementKind)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (z w : CompactRadialProfile) (us : List RadialPathFactor) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hs : ∀ u ∈ us, u.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let Q := kind.operator Ω v t z w τ hτ
    IsTraceClass (Q * radialPathOperator Ω v τ hτ us) ∧
      ‖operatorTrace (Q * radialPathOperator Ω v τ hτ us)‖ ≤
        radialComplementaryPathConstant kind T τ z w us * relativeHeatMass Ω hfinite := by
  cases he : radialPathFirstDamped us with
  | none =>
    have h := kind.projectionPath_trace_le Ω hfinite hpos hd (radialPathProjectionPart us) z w
      hz hw (radialPathProjectionPart_enclosed us hs) ht htT hp hτ
    dsimp only at h ⊢
    rw [radialComplementaryPathConstant, he, radialPathOperator_noDamped Ω v hτ us he]
    exact h
  | some s =>
    have hmem : .damped s.left s.right ∈ us := by
      rw [radialPathFirstDamped_spec us s he]
      exact List.mem_append_right _ (List.mem_cons_self)
    have hs' : v + s.left.radius ≤ t ∧ v + s.right.radius ≤ t := hs _ hmem
    have h := kind.supportedPath_trace_le Ω hfinite hpos hd z w s.left s.right s.before s.after
      hz hw hs'.1 hs'.2 ht htT hp hτ
    dsimp only at h ⊢
    rw [radialComplementaryPathConstant, he, radialPathOperator_firstDamped Ω v hτ us s he]
    simpa only [mul_assoc] using h

theorem uniform_radialDisplacement_complementaryPaths {T : ℝ} (_hT : 0 ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ, ∀ kind : RadialDisplacementKind,
          ∀ z w : CompactRadialProfile, ∀ us : List RadialPathFactor,
            v + z.radius ≤ t → v + w.radius ≤ t → (∀ u ∈ us, u.Enclosed v t) →
              ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                IsTraceClass (kind.operator Ω v t z w τ hτ * radialPathOperator Ω v τ hτ us) ∧
                  ‖operatorTrace (kind.operator Ω v t z w τ hτ * radialPathOperator Ω v τ hτ us)‖ ≤
                    radialComplementaryPathConstant kind T τ z w us * relativeHeatMass Ω hfinite := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v kind z w us hz hw hs τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  exact radialDisplacement_complementaryPath_trace_le kind Ω hfinite hpos hd4 z w us
    hz hw hs ht htT hp hτ

end HighDimensionalNeumannPolya
