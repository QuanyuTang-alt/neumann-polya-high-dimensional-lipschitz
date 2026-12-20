module

public import HighDimensionalNeumannPolya.BudgetedSourceSingleDampedTrace

/-!
Two genuine original radial damped kernels control an arbitrary mixed source
word. All remaining scalar coefficients use their fixed value budgets.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def RadialKernelKind.normBudget (τ : ℝ≥0) : RadialKernelKind → ℝ
  | .position => 1
  | .damped => 2 / τ

theorem RadialKernelKind.normBudget_nonneg (τ : ℝ≥0) (k : RadialKernelKind) :
    0 ≤ k.normBudget τ := by cases k <;> dsimp only [normBudget] <;> positivity

theorem RadialKernelKind.norm_operator_le (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (k : RadialKernelKind) :
    ‖k.operator Ω τ hτ‖ ≤ k.normBudget τ := by
  cases k with
  | position => exact norm_positionProjection_le Ω
  | damped => exact norm_dampedPositionOperator_le Ω hτ

def budgetedSourceCompactWordBudget (τ : ℝ≥0) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) : ℝ :=
  (as.map (fun a => (a.weight.bound : ℝ) * a.kind.normBudget τ * C.bound)).prod

theorem budgetedSourceCompactWordBudget_nonneg (τ : ℝ≥0) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) :
    0 ≤ budgetedSourceCompactWordBudget τ C as := by
  apply List.prod_nonneg
  intro b hb
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
  exact mul_nonneg (mul_nonneg a.weight.bound.coe_nonneg (a.kind.normBudget_nonneg τ))
    C.bound.coe_nonneg

theorem budgetedSourceCompactWordOperator_norm_le (Ω : Opens (Point d))
    (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) :
    ‖budgetedSourceCompactWordOperator Ω v τ hτ C as‖ ≤
      budgetedSourceCompactWordBudget τ C as := by
  induction as with
  | nil =>
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (by intro x; change ‖x‖ ≤ 1 * ‖x‖; rw [one_mul])
  | cons a as ih =>
    have hn : ‖a.operator Ω τ hτ * (C.symbol v).operator volume‖ ≤
        a.weight.bound * a.kind.normBudget τ * C.bound := by
      apply (norm_mul_le _ _).trans
      exact mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul a.weight.norm_operator_le
          (a.kind.norm_operator_le Ω τ hτ) (norm_nonneg _) a.weight.bound.coe_nonneg))
        ((C.symbol v).norm_operator_le volume) (norm_nonneg _)
        (mul_nonneg a.weight.bound.coe_nonneg (a.kind.normBudget_nonneg τ))
    change ‖(a.operator Ω τ hτ * (C.symbol v).operator volume) *
      budgetedSourceCompactWordOperator Ω v τ hτ C as‖ ≤
      (a.weight.bound * a.kind.normBudget τ * C.bound) * budgetedSourceCompactWordBudget τ C as
    exact (norm_mul_le _ _).trans (mul_le_mul hn ih (norm_nonneg _)
      (mul_nonneg (mul_nonneg a.weight.bound.coe_nonneg (a.kind.normBudget_nonneg τ))
        C.bound.coe_nonneg))

theorem BudgetedSourceLetter.damped_compactOperator (Ω : Opens (Point d))
    (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (q : BudgetedSourceLetter d) (hk : q.kind = .damped)
    (hC : ∀ ξ, (C.symbol v).symbol ξ * q.weight.symbol.symbol ξ = q.weight.symbol.symbol ξ) :
    q.operator Ω τ hτ * (C.symbol v).operator volume =
      q.weight.symbol.operator volume * radialDampedOperator Ω v C C τ hτ := by
  have hc : q.weight.symbol.operator volume * (C.symbol v).operator volume =
      q.weight.symbol.operator volume := by
    rw [boundedSymbol_operator_mul_comm volume q.weight.symbol (C.symbol v),
      ← boundedSymbolMul_operator]
    exact BoundedSymbol.operator_eq_of_symbol_eq _ volume _ hC
  simp only [BudgetedSourceLetter.operator, hk, RadialKernelKind.operator,
    radialDampedOperator, ← mul_assoc, hc]

def budgetedSourceTwoDampedConstant (τ : ℝ≥0) (T : ℝ) (C : CompactRadialProfile)
    (q s : BudgetedSourceLetter d) (before between after : List (BudgetedSourceLetter d)) : ℝ :=
  budgetedSourceCompactWordBudget τ C before * budgetedSourceCompactWordBudget τ C between *
    budgetedSourceCompactWordBudget τ C after * q.weight.bound * s.weight.bound *
      Real.sqrt (radialDampedSquareConstant T C C) * Real.sqrt (radialDampedSquareConstant T C C)

theorem budgetedSourceTwoDampedConstant_nonneg (τ : ℝ≥0) (T : ℝ) (C : CompactRadialProfile)
    (q s : BudgetedSourceLetter d) (before between after : List (BudgetedSourceLetter d)) :
    0 ≤ budgetedSourceTwoDampedConstant τ T C q s before between after := by
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (budgetedSourceCompactWordBudget_nonneg τ C before)
      (budgetedSourceCompactWordBudget_nonneg τ C between))
      (budgetedSourceCompactWordBudget_nonneg τ C after))
      q.weight.bound.coe_nonneg) s.weight.bound.coe_nonneg)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

set_option maxHeartbeats 800000 in
theorem smallMultiplier_budgetedSourceTwoDamped_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {η : ℝ} (hη : 0 < η) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, ‖m.symbol ξ‖ ≤ η)
    (C : CompactRadialProfile) (q s : BudgetedSourceLetter d)
    (before between after : List (BudgetedSourceLetter d))
    (hq : q.kind = .damped) (hs : s.kind = .damped)
    {v t T : ℝ} (hCt : v + C.radius ≤ t)
    (hC : ∀ a ∈ before ++ q :: (between ++ s :: after), ∀ ξ,
      (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ = a.weight.symbol.symbol ξ)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    ‖budgetedSourceMarkedRelativeTrace Ω τ hτ m
      (before ++ q :: (between ++ s :: after))‖ ≤
      η * budgetedSourceTwoDampedConstant τ T C q s before between after *
        relativeHeatMass Ω hfinite := by
  let S := radialDampedOperator Ω v C C τ hτ
  let A := budgetedSourceCompactWordOperator Ω v τ hτ C between * s.weight.symbol.operator volume
  let Z := budgetedSourceCompactWordOperator Ω v τ hτ C after * m.operator volume *
    budgetedSourceCompactWordOperator Ω v τ hτ C before * q.weight.symbol.operator volume
  have hS := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd C C
    hCt hCt ht htT hp hτ
  have hnA : ‖A‖ ≤ budgetedSourceCompactWordBudget τ C between * s.weight.bound :=
    (norm_mul_le _ _).trans (mul_le_mul
      (budgetedSourceCompactWordOperator_norm_le Ω v τ hτ C between)
      s.weight.norm_operator_le (norm_nonneg _) (budgetedSourceCompactWordBudget_nonneg τ C between))
  have hnZ : ‖Z‖ ≤ η * (budgetedSourceCompactWordBudget τ C after *
      budgetedSourceCompactWordBudget τ C before * q.weight.bound) := by
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul
        (budgetedSourceCompactWordOperator_norm_le Ω v τ hτ C after)
        (m.norm_operator_le_of_small_symbol hη hm) (norm_nonneg _)
        (budgetedSourceCompactWordBudget_nonneg τ C after)))
      (budgetedSourceCompactWordOperator_norm_le Ω v τ hτ C before) (norm_nonneg _)
      (mul_nonneg (budgetedSourceCompactWordBudget_nonneg τ C after) hη.le)))
      q.weight.norm_operator_le (norm_nonneg _)
      (mul_nonneg (mul_nonneg (budgetedSourceCompactWordBudget_nonneg τ C after) hη.le)
        (budgetedSourceCompactWordBudget_nonneg τ C before))).trans_eq
    ring
  have hpair := twoPositionFactors_relativeTrace_le hS.1 hS.1 A Z
    (relativeHeatMass_nonneg Ω hfinite hpos hd) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hS.2 hS.2
  have hqmem : q ∈ before ++ q :: (between ++ s :: after) :=
    List.mem_append_right _ List.mem_cons_self
  have hsmem : s ∈ before ++ q :: (between ++ s :: after) :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
  have heTrace : operatorTrace (m.operator volume *
      budgetedSourceCompactWordOperator Ω v τ hτ C (before ++ q :: (between ++ s :: after))) =
      operatorTrace (S * A * S * Z) := by
    rw [budgetedSourceCompactWordOperator_append]
    change operatorTrace (m.operator volume * (budgetedSourceCompactWordOperator Ω v τ hτ C before *
      (q.operator Ω τ hτ * (C.symbol v).operator volume *
        budgetedSourceCompactWordOperator Ω v τ hτ C (between ++ s :: after)))) = _
    rw [BudgetedSourceLetter.damped_compactOperator Ω v τ hτ C q hq (hC q hqmem),
      budgetedSourceCompactWordOperator_append]
    change operatorTrace (m.operator volume * (budgetedSourceCompactWordOperator Ω v τ hτ C before *
      (q.weight.symbol.operator volume * S * (budgetedSourceCompactWordOperator Ω v τ hτ C between *
        (s.operator Ω τ hτ * (C.symbol v).operator volume *
          budgetedSourceCompactWordOperator Ω v τ hτ C after))))) = _
    rw [BudgetedSourceLetter.damped_compactOperator Ω v τ hτ C s hs (hC s hsmem)]
    have hcyc := operatorTrace_cyclic
      (((radialDampedOperator_trace_zero Ω hfinite C C hCt hCt hτ).1.comp_right A).comp_right
        (S * budgetedSourceCompactWordOperator Ω v τ hτ C after))
      (m.operator volume * budgetedSourceCompactWordOperator Ω v τ hτ C before *
        q.weight.symbol.operator volume)
    simpa only [← ContinuousLinearMap.mul_def, A, Z, mul_assoc] using hcyc
  have hlen : 2 ≤ (before ++ q :: (between ++ s :: after)).length := by
    simp only [List.length_append, List.length_cons]; omega
  unfold budgetedSourceMarkedRelativeTrace
  rw [budgetedSourceFreeCoefficient_of_damped_mem Ω _ q hqmem hq, zero_mul, sub_zero,
    ← budgetedSourceCompactWordOperator_marked_trace_eq_of_length Ω hfinite v τ hτ C _ hlen hC m,
    heTrace]
  apply hpair.2.trans
  have hn := mul_le_mul hnA hnZ (norm_nonneg _)
    (mul_nonneg (budgetedSourceCompactWordBudget_nonneg τ C between) s.weight.bound.coe_nonneg)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (relativeHeatMass_nonneg Ω hfinite hpos hd)).trans_eq
        (by dsimp only [budgetedSourceTwoDampedConstant]; ring)

end HighDimensionalNeumannPolya
