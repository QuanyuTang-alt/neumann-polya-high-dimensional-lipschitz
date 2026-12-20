module

public import HighDimensionalNeumannPolya.RadialDampedTrace
public import HighDimensionalNeumannPolya.PrefixProjectionWords

/-!
The complementary projection path of an actual radial damped factor.
Its collapse retains the single two-kernel trace. Two damped factors
can have arbitrary finite bounded radial paths between them.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem radialDamped_projectionWord_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (us : List CompactRadialProfile) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hs : ∀ u ∈ us, v + u.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let letters := us.map (fun u => u.letter (d := d) T v)
    let S := radialDampedOperator Ω v z w τ hτ
    IsTraceClass (S * projectionWord (positionProjection Ω) letters) ∧
      ‖operatorTrace (S * projectionWord (positionProjection Ω) letters)‖ ≤
        (2 * Real.sqrt (radialDampedSquareConstant T z w) * radialCommutatorBudget T us +
          radialDampedSingleConstant T (CompactRadialProfile.withEndpoint us z) w) *
            relativeHeatMass Ω hfinite := by
  let letters := us.map (fun u => u.letter (d := d) T v)
  let U := projectionFreeProduct letters
  let P := positionProjection Ω
  let S := radialDampedOperator Ω v z w τ hτ
  let z' := CompactRadialProfile.withEndpoint us z
  let S' := radialDampedOperator Ω v z' w τ hτ
  have hSclass : IsTraceClass S := (radialDampedOperator_trace_zero Ω hfinite z w hz hw hτ).1
  have hS := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w hz hw ht htT hp hτ
  have hc : ∀ u ∈ letters, ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
    exact y.letter_controlled Ω hfinite hpos hd (hs y hy) ht htT hp
  have hUS : U * S = S' := radialDampedOperator_left_product Ω v T us z w hτ
  have hetrace : operatorTrace (S * (P * U)) = operatorTrace (P * S') := by
    have hs1 := operatorTrace_cyclic (hSclass.comp_right P) U
    have hs2 := operatorTrace_cyclic (hSclass.comp_left U) P
    calc
      _ = operatorTrace (U * (S * P)) := by
        simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hs1.symm
      _ = operatorTrace (P * (U * S)) := by
        simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hs2.symm
      _ = _ := by rw [hUS]
  have hsingle := radialDamped_projection_trace_le_of_support Ω hfinite hpos hd z' w
    (CompactRadialProfile.withEndpoint_supported us z hz) (w.physical_supported hw)
    ht htT hp hτ
  have hnSingle : ‖operatorTrace (S * (P * U))‖ ≤
      radialDampedSingleConstant T z' w * relativeHeatMass Ω hfinite := by
    rw [hetrace]
    exact hsingle.2
  have h := onePositionFactor_projectionWord_trace_le P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (Real.sqrt_nonneg _) letters hc hS.1 hS.2 (hSclass.comp_right (P * U)) hnSingle
  have hb : projectionCommutatorBudget letters = radialCommutatorBudget T us :=
    (radialProjectionWord_budgets (d := d) T v us).2.1
  rw [hb] at h
  exact h

theorem uniform_radialDamped_projectionWords {T : ℝ} (_hT : 0 ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ,
          ∀ us : List CompactRadialProfile, ∀ z w : CompactRadialProfile,
            v + z.radius ≤ t → v + w.radius ≤ t →
              (∀ u ∈ us, v + u.radius ≤ t) →
                ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                  IsTraceClass (radialDampedOperator Ω v z w τ hτ *
                    projectionWord (positionProjection Ω) (us.map (fun u => u.letter T v))) ∧
                  ‖operatorTrace (radialDampedOperator Ω v z w τ hτ *
                    projectionWord (positionProjection Ω) (us.map (fun u => u.letter T v)))‖ ≤
                    (2 * Real.sqrt (radialDampedSquareConstant T z w) *
                      radialCommutatorBudget T us +
                        radialDampedSingleConstant T (CompactRadialProfile.withEndpoint us z) w) *
                          relativeHeatMass Ω hfinite := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v us z w hz hw hs τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  exact radialDamped_projectionWord_trace_le Ω hfinite hpos hd4 us z w hz hw hs ht htT hp hτ

inductive RadialPathFactor
  | multiplier (u : CompactRadialProfile)
  | projection
  | damped (z w : CompactRadialProfile)

def RadialPathFactor.operator (Ω : Opens (Point d)) (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) :
    RadialPathFactor → FreeL2 d →L[ℂ] FreeL2 d
  | .multiplier u => (u.symbol v).operator volume
  | .projection => positionProjection Ω
  | .damped z w => radialDampedOperator Ω v z w τ hτ

def RadialPathFactor.budget (τ : ℝ≥0) : RadialPathFactor → ℝ
  | .multiplier u => u.bound
  | .projection => 1
  | .damped z w => (z.bound : ℝ) * (2 / τ) * w.bound

theorem RadialPathFactor.budget_nonneg (τ : ℝ≥0) (u : RadialPathFactor) :
    0 ≤ u.budget τ := by
  cases u <;> simp only [budget] <;> positivity

theorem RadialPathFactor.operator_norm_le (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (u : RadialPathFactor) :
    ‖u.operator Ω v τ hτ‖ ≤ u.budget τ := by
  cases u with
  | multiplier u => exact (u.symbol v).norm_operator_le volume
  | projection => exact norm_positionProjection_le Ω
  | damped z w => exact radialDampedOperator_norm_le Ω v z w hτ

def radialPathOperator (Ω : Opens (Point d)) (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (us : List RadialPathFactor) : FreeL2 d →L[ℂ] FreeL2 d :=
  (us.map (fun u => u.operator Ω v τ hτ)).prod

def radialPathBudget (τ : ℝ≥0) (us : List RadialPathFactor) : ℝ :=
  (us.map (fun u => u.budget τ)).prod

theorem radialPathBudget_nonneg (τ : ℝ≥0) (us : List RadialPathFactor) :
    0 ≤ radialPathBudget τ us :=
  List.prod_nonneg (by
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact u.budget_nonneg τ)

theorem radialPathOperator_norm_le (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (us : List RadialPathFactor) :
    ‖radialPathOperator Ω v τ hτ us‖ ≤ radialPathBudget τ us := by
  induction us with
  | nil =>
    change ‖(1 : FreeL2 d →L[ℂ] FreeL2 d)‖ ≤ 1
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (by intro x; change ‖x‖ ≤ 1 * ‖x‖; rw [one_mul])
  | cons u us ih =>
    simp only [radialPathOperator, radialPathBudget, List.map_cons, List.prod_cons] at ⊢
    exact (norm_mul_le _ _).trans
      (mul_le_mul (u.operator_norm_le Ω v hτ) ih (norm_nonneg _) (u.budget_nonneg τ))

theorem two_radialDamped_factors_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w x y : CompactRadialProfile) (us vs : List RadialPathFactor)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hx : v + x.radius ≤ t) (hy : v + y.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let A := radialDampedOperator Ω v z w τ hτ
    let B := radialDampedOperator Ω v x y τ hτ
    let Y := radialPathOperator Ω v τ hτ us
    let Z := radialPathOperator Ω v τ hτ vs
    IsTraceClass (A * Y * B * Z) ∧
      ‖operatorTrace (A * Y * B * Z)‖ ≤
        radialPathBudget τ us * radialPathBudget τ vs *
          Real.sqrt (radialDampedSquareConstant T z w) *
            Real.sqrt (radialDampedSquareConstant T x y) * relativeHeatMass Ω hfinite := by
  have hA := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w hz hw ht htT hp hτ
  have hB := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd x y hx hy ht htT hp hτ
  have h := twoPositionFactors_relativeTrace_le hA.1 hB.1
    (radialPathOperator Ω v τ hτ us) (radialPathOperator Ω v τ hτ vs)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hA.2 hB.2
  refine ⟨h.1, h.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul (radialPathOperator_norm_le Ω v hτ us)
      (radialPathOperator_norm_le Ω v hτ vs) (norm_nonneg _) (radialPathBudget_nonneg τ us))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
          (relativeHeatMass_nonneg Ω hfinite hpos hd)

theorem radialDamped_path_hilbertSchmidt_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w : CompactRadialProfile) (us vs : List RadialPathFactor)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let Y := radialPathOperator Ω v τ hτ us
    let Z := radialPathOperator Ω v τ hτ vs
    let S := radialDampedOperator Ω v z w τ hτ
    IsHilbertSchmidt (Y * S * Z) ∧
      hilbertSchmidtNorm (Y * S * Z) ≤
        radialPathBudget τ us * radialPathBudget τ vs *
          Real.sqrt (radialDampedSquareConstant T z w) *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hS := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w hz hw ht htT hp hτ
  let Y := radialPathOperator Ω v τ hτ us
  let Z := radialPathOperator Ω v τ hτ vs
  have hYS : IsHilbertSchmidt (Y * radialDampedOperator Ω v z w τ hτ) :=
    hS.1.comp_left Y
  refine ⟨hYS.comp_right Z, ?_⟩
  have h := (hilbertSchmidtNorm_comp_right_le hYS Z).trans
    (mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_comp_left_le hS.1 Y) (norm_nonneg Z))
  change hilbertSchmidtNorm (Y * radialDampedOperator Ω v z w τ hτ * Z) ≤ _ at h
  apply h.trans
  have hb := mul_le_mul
    (mul_le_mul (radialPathOperator_norm_le Ω v hτ vs) (radialPathOperator_norm_le Ω v hτ us)
      (norm_nonneg _) (radialPathBudget_nonneg τ vs))
    hS.2 (hilbertSchmidtNorm_nonneg _)
      (mul_nonneg (radialPathBudget_nonneg τ vs) (radialPathBudget_nonneg τ us))
  calc
    ‖Z‖ * (‖Y‖ * hilbertSchmidtNorm (radialDampedOperator Ω v z w τ hτ)) =
        ‖radialPathOperator Ω v τ hτ vs‖ * ‖radialPathOperator Ω v τ hτ us‖ *
          hilbertSchmidtNorm (radialDampedOperator Ω v z w τ hτ) := by dsimp only [Y, Z]; ring
    _ ≤ radialPathBudget τ vs * radialPathBudget τ us *
        (Real.sqrt (radialDampedSquareConstant T z w) *
          Real.sqrt (relativeHeatMass Ω hfinite)) := hb
    _ = _ := by ring

end HighDimensionalNeumannPolya
