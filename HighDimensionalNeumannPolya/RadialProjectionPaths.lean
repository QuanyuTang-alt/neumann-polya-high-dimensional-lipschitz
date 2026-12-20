module

public import HighDimensionalNeumannPolya.ProjectionPathWords
public import HighDimensionalNeumannPolya.RadialSquarePaths

/-!
Arbitrarily ordered radial multipliers and position projections. The free
product retains exactly the radial profiles, in their original order.
All three supported displacement factors have an actual trace bound
against every such complementary path, including the empty path.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

inductive RadialProjectionPathFactor
  | multiplier (u : CompactRadialProfile)
  | projection

def RadialProjectionPathFactor.toRadial : RadialProjectionPathFactor → RadialPathFactor
  | .multiplier u => .multiplier u
  | .projection => .projection

variable {d : ℕ}

def RadialProjectionPathFactor.toProjection (T v : ℝ) :
    RadialProjectionPathFactor → ProjectionPathFactor (FreeL2 d)
  | .multiplier u => .letter (u.letter T v)
  | .projection => .projection

def radialProjectionPathProfiles : List RadialProjectionPathFactor → List CompactRadialProfile
  | [] => []
  | .multiplier u :: us => u :: radialProjectionPathProfiles us
  | .projection :: us => radialProjectionPathProfiles us

theorem radialProjectionPath_freeProduct (T v : ℝ) (us : List RadialProjectionPathFactor) :
    projectionPathFreeProduct (us.map (fun u => u.toProjection (d := d) T v)) =
      projectionFreeProduct ((radialProjectionPathProfiles us).map (fun u => u.letter T v)) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | multiplier u =>
      exact congrArg (fun X => (u.letter T v).operator * X) ih
    | projection =>
      exact ih

theorem radialProjectionPath_word (Ω : Opens (Point d)) (T v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (us : List RadialProjectionPathFactor) :
    projectionPathWord (positionProjection Ω) (us.map (fun u => u.toProjection T v)) =
      radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | multiplier u => exact congrArg (fun X => (u.symbol v).operator volume * X) ih
    | projection => exact congrArg (fun X => positionProjection Ω * X) ih

theorem radialProjectionPath_budgets (T v : ℝ) (us : List RadialProjectionPathFactor) :
    projectionPathProductBudget (us.map (fun u => u.toProjection (d := d) T v)) =
        radialProductBudget (radialProjectionPathProfiles us) ∧
      projectionPathCommutatorBudget (us.map (fun u => u.toProjection (d := d) T v)) =
        radialCommutatorBudget T (radialProjectionPathProfiles us) := by
  induction us with
  | nil => exact ⟨rfl, rfl⟩
  | cons u us ih =>
    cases u with
    | multiplier u =>
      change (u.bound : ℝ) * projectionPathProductBudget
          (us.map (fun u => u.toProjection (d := d) T v)) =
            (u.bound : ℝ) * radialProductBudget (radialProjectionPathProfiles us) ∧
        (u.bound : ℝ) * projectionPathCommutatorBudget (us.map (fun u => u.toProjection (d := d) T v)) +
            (u.commutatorBound T : ℝ) * projectionPathProductBudget
              (us.map (fun u => u.toProjection (d := d) T v)) =
          (u.bound : ℝ) * radialCommutatorBudget T (radialProjectionPathProfiles us) +
            (u.commutatorBound T : ℝ) * radialProductBudget (radialProjectionPathProfiles us)
      rw [ih.1, ih.2]
      exact ⟨rfl, rfl⟩
    | projection =>
      exact ih

theorem radialProjectionPath_controlled (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (us : List RadialProjectionPathFactor) {T v t : ℝ}
    (hs : ∀ u ∈ radialProjectionPathProfiles us, v + u.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    ∀ u ∈ us.map (fun u => u.toProjection T v),
      ProjectionPathControlled (positionProjection Ω) (relativeHeatMass Ω hfinite) u := by
  induction us with
  | nil =>
    intro u hu
    exact False.elim (List.not_mem_nil hu)
  | cons u us ih =>
    have hs' : ∀ w ∈ radialProjectionPathProfiles us, v + w.radius ≤ t := by
      intro w hw
      cases u with
      | multiplier u => exact hs w (by simp only [radialProjectionPathProfiles, List.mem_cons, hw, or_true])
      | projection => exact hs w hw
    intro w hw
    simp only [List.map_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · cases u with
      | multiplier u =>
        exact u.letter_controlled Ω hfinite hpos hd
          (hs u (by simp only [radialProjectionPathProfiles, List.mem_cons, true_or])) ht htT hp
      | projection => trivial
    · exact ih hs' w hw

theorem radialDampedOperator_trace_zero_of_support (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (z w : CompactRadialProfile) {v t : ℝ}
    (hz : PhysicalSupported (d := d) 0 t (z.physical v))
    (hw : PhysicalSupported (d := d) 0 t (w.physical v))
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (radialDampedOperator Ω v z w τ hτ) ∧
      operatorTrace (radialDampedOperator Ω v z w τ hτ) = 0 := by
  rw [radialDampedOperator_eq_supported_of_support Ω z w hz hw hτ]
  exact supportedDampedOperator_trace_zero Ω hfinite hτ (z.physical_smooth v)
    (w.physical_smooth v) hz hw

theorem radialSquareOperator_trace_zero_of_support (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (z w : CompactRadialProfile) {v t : ℝ}
    (hz : PhysicalSupported (d := d) 0 t (z.physical v))
    (hw : PhysicalSupported (d := d) 0 t (w.physical v)) :
    IsTraceClass (radialSquareOperator Ω v t z w) ∧
      operatorTrace (radialSquareOperator Ω v t z w) = 0 := by
  have hA := frozenSupported_positionSandwich_isTraceClass Ω hfinite 0 t (z.symbol v) (w.symbol v)
    (z.symbol_frozenSupported hz) (w.symbol_frozenSupported hw)
  change IsTraceClass ((z.symbol v).operator volume *
    momentumDoubleCommutator _ (positionProjection Ω) * (w.symbol v).operator volume) ∧
    operatorTrace ((z.symbol v).operator volume *
      momentumDoubleCommutator _ (positionProjection Ω) * (w.symbol v).operator volume) = 0
  rw [momentumDoubleCommutator_sandwich]
  exact momentumDoubleCommutator_trace_zero _ hA

theorem radialDampedSquareOperator_trace_zero_of_support (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (z w : CompactRadialProfile) {v t : ℝ}
    (hz : PhysicalSupported (d := d) 0 t (z.physical v))
    (hw : PhysicalSupported (d := d) 0 t (w.physical v))
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (radialDampedSquareOperator Ω v t z w τ hτ) ∧
      operatorTrace (radialDampedSquareOperator Ω v t z w τ hτ) = 0 :=
  dampedSquareSandwich_trace_zero Ω hfinite 0 t hτ (z.symbol v) (w.symbol v)
    (z.symbol_frozenSupported hz) (w.symbol_frozenSupported hw)

theorem radialDamped_projectionPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (us : List RadialProjectionPathFactor) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hs : ∀ u ∈ radialProjectionPathProfiles us, v + u.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let ps := radialProjectionPathProfiles us
    let S := radialDampedOperator Ω v z w τ hτ
    IsTraceClass (S * radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial)) ∧
      ‖operatorTrace (S * radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial))‖ ≤
        (Real.sqrt (radialDampedSquareConstant T z w) * radialCommutatorBudget T ps +
          radialDampedSingleConstant T (CompactRadialProfile.withEndpoint ps z) w) *
            relativeHeatMass Ω hfinite := by
  let ps := radialProjectionPathProfiles us
  let z' := CompactRadialProfile.withEndpoint ps z
  have hz' := CompactRadialProfile.withEndpoint_supported (d := d) ps z hz
  have hw' := w.physical_supported (d := d) hw
  have hS := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w hz hw ht htT hp hτ
  have hclass := (radialDampedOperator_trace_zero Ω hfinite z w hz hw hτ).1
  have hsingle := radialDamped_projection_trace_le_of_support Ω hfinite hpos hd z' w
    hz' hw' ht htT hp hτ
  have hzero := (radialDampedOperator_trace_zero_of_support Ω hfinite z' w hz' hw' hτ).2
  have hmerge : projectionPathFreeProduct (us.map (fun u => u.toProjection (d := d) T v)) *
      radialDampedOperator Ω v z w τ hτ = radialDampedOperator Ω v z' w τ hτ := by
    rw [radialProjectionPath_freeProduct]
    exact radialDampedOperator_left_product Ω v T ps z w hτ
  have h := onePositionFactor_projectionPath_mergedTrace_le (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) (Real.sqrt_nonneg _)
    (radialDampedSingleConstant_nonneg T z' w) _
    (radialProjectionPath_controlled Ω hfinite hpos hd us hs ht htT hp)
    hclass hS.1 hS.2 hmerge hzero hsingle.2
  rw [radialProjectionPath_word Ω T v hτ, (radialProjectionPath_budgets (d := d) T v us).2] at h
  exact h

theorem radialSquare_projectionPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (us : List RadialProjectionPathFactor) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hs : ∀ u ∈ radialProjectionPathProfiles us, v + u.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let ps := radialProjectionPathProfiles us
    let Q := radialSquareOperator Ω v t z w
    IsTraceClass (Q * radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial)) ∧
      ‖operatorTrace (Q * radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial))‖ ≤
        (Real.sqrt (radialDampedSquareConstant T z w) * radialCommutatorBudget T ps +
          radialDampedSingleConstant T (CompactRadialProfile.withEndpoint ps z) w) *
            relativeHeatMass Ω hfinite := by
  let ps := radialProjectionPathProfiles us
  let z' := CompactRadialProfile.withEndpoint ps z
  have hz' := CompactRadialProfile.withEndpoint_supported (d := d) ps z hz
  have hw' := w.physical_supported (d := d) hw
  have hQ := radialSquareOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w hz hw ht htT hp
  have hclass := (radialSquareOperator_trace_zero Ω hfinite z w hz hw).1
  have hsingle := radialSquare_projection_trace_le_of_support Ω hfinite hpos hd z' w
    hz' hw' ht htT hp
  have hzero := (radialSquareOperator_trace_zero_of_support Ω hfinite z' w hz' hw').2
  have hmerge : projectionPathFreeProduct (us.map (fun u => u.toProjection (d := d) T v)) *
      radialSquareOperator Ω v t z w = radialSquareOperator Ω v t z' w := by
    rw [radialProjectionPath_freeProduct]
    exact radialSquareOperator_left_product Ω v t T ps z w
  have h := onePositionFactor_projectionPath_mergedTrace_le (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) (Real.sqrt_nonneg _)
    (radialDampedSingleConstant_nonneg T z' w) _
    (radialProjectionPath_controlled Ω hfinite hpos hd us hs ht htT hp)
    hclass hQ.1 hQ.2 hmerge hzero hsingle.2
  rw [radialProjectionPath_word Ω T v hτ, (radialProjectionPath_budgets (d := d) T v us).2] at h
  exact h

theorem radialDampedSquare_projectionPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (us : List RadialProjectionPathFactor) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hs : ∀ u ∈ radialProjectionPathProfiles us, v + u.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let ps := radialProjectionPathProfiles us
    let Q := radialDampedSquareOperator Ω v t z w τ hτ
    IsTraceClass (Q * radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial)) ∧
      ‖operatorTrace (Q * radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial))‖ ≤
        (Real.sqrt (radialDampedSquareInsertionConstant T z w) * radialCommutatorBudget T ps +
          radialDampedSquareSingleConstant T (CompactRadialProfile.withEndpoint ps z) w) *
            relativeHeatMass Ω hfinite := by
  let ps := radialProjectionPathProfiles us
  let z' := CompactRadialProfile.withEndpoint ps z
  have hz' := CompactRadialProfile.withEndpoint_supported (d := d) ps z hz
  have hw' := w.physical_supported (d := d) hw
  have hQ := radialDampedSquareOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w hz hw ht htT hp hτ
  have hclass := (radialDampedSquareOperator_trace_zero Ω hfinite z w hz hw hτ).1
  have hsingle := radialDampedSquare_projection_trace_le_of_support Ω hfinite hpos hd z' w
    hz' hw' ht htT hp hτ
  have hzero := (radialDampedSquareOperator_trace_zero_of_support Ω hfinite z' w hz' hw' hτ).2
  have hmerge : projectionPathFreeProduct (us.map (fun u => u.toProjection (d := d) T v)) *
      radialDampedSquareOperator Ω v t z w τ hτ = radialDampedSquareOperator Ω v t z' w τ hτ := by
    rw [radialProjectionPath_freeProduct]
    exact radialDampedSquareOperator_left_product Ω v t T ps z w hτ
  have hK : 0 ≤ radialDampedSquareSingleConstant T z' w := by
    unfold radialDampedSquareSingleConstant
    exact mul_nonneg (mul_nonneg (mul_nonneg z'.bound.coe_nonneg w.bound.coe_nonneg)
      (frozenOverlapMassBound_nonneg _ _ _)) (displacementGaussianHeatConstant_pos _ _).le
  have h := onePositionFactor_projectionPath_mergedTrace_le (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) (Real.sqrt_nonneg _) hK _
    (radialProjectionPath_controlled Ω hfinite hpos hd us hs ht htT hp)
    hclass hQ.1 hQ.2 hmerge hzero hsingle.2
  rw [radialProjectionPath_word Ω T v hτ, (radialProjectionPath_budgets (d := d) T v us).2] at h
  exact h

end HighDimensionalNeumannPolya
