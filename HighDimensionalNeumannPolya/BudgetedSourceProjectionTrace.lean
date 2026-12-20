module

public import HighDimensionalNeumannPolya.BudgetedSourceWords

/-!
The relative trace of a literal source word consisting of position kernels,
with arbitrary compact scalar coefficients. Its free term is the genuine
volume integral, and the small mark retains its factor through every merge.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem budgetedSourceProjectionWord_eq (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (as : List (BudgetedSourceLetter d))
    (hk : ∀ a ∈ as, a.kind = .position) :
    projectionWord (positionProjection Ω) (as.map (fun a => a.weight.letter)) =
      positionProjection Ω * budgetedSourceWordOperator Ω τ hτ as := by
  induction as with
  | nil =>
    change positionProjection Ω = positionProjection Ω * 1
    exact (mul_one _).symm
  | cons a as ih =>
    have ht := ih (fun b hb => hk b (List.mem_cons_of_mem a hb))
    change positionProjection Ω * a.weight.symbol.operator volume *
      projectionWord (positionProjection Ω) (as.map (fun b => b.weight.letter)) = _
    rw [ht]
    simp only [budgetedSourceWordOperator, List.map_cons, List.prod_cons,
      BudgetedSourceLetter.operator, hk a List.mem_cons_self, RadialKernelKind.operator, mul_assoc]

theorem budgetedSourceProjectionWord_right (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (as : List (BudgetedSourceLetter d)) (hne : as ≠ [])
    (hk : ∀ a ∈ as, a.kind = .position) :
    budgetedSourceWordOperator Ω τ hτ as * positionProjection Ω =
      budgetedSourceWordOperator Ω τ hτ as := by
  induction as with
  | nil => exact (hne rfl).elim
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [budgetedSourceWordOperator, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, BudgetedSourceLetter.operator, hk a List.mem_cons_self,
        RadialKernelKind.operator, mul_assoc, positionProjection_idempotent]
    | cons b bs =>
      have ht := ih (List.cons_ne_nil _ _) (fun x hx => hk x (List.mem_cons_of_mem a hx))
      change (a.operator Ω τ hτ * budgetedSourceWordOperator Ω τ hτ (b :: bs)) *
        positionProjection Ω = _
      rw [mul_assoc, ht]
      rfl

theorem budgetedSourceFreeSymbol_operator (as : List (BudgetedSourceLetter d)) :
    (budgetedSourceFreeSymbol as).operator volume =
      projectionFreeProduct (as.map (fun a => a.weight.letter)) := by
  induction as with
  | nil => exact boundedSymbolOne_operator volume
  | cons a as ih =>
    change (boundedSymbolMul a.weight.boundedSymbol (budgetedSourceFreeSymbol as)).operator volume = _
    rw [boundedSymbolMul_operator, BudgetedSymbol.boundedSymbol_operator, ih]
    rfl

theorem budgetedSourceFreeCoefficient_all_position (Ω : Opens (Point d))
    (as : List (BudgetedSourceLetter d)) (hk : ∀ a ∈ as, a.kind = .position) :
    budgetedSourceFreeCoefficient Ω as = (domainVolume (Ω : Set (Point d)) : ℂ) := by
  have hp : (as.map (fun a => a.kind.freeScalar)).prod = 1 := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons, List.prod_cons, hk a List.mem_cons_self]
      change (1 : ℂ) * _ = 1
      rw [one_mul]
      exact ih (fun b hb => hk b (List.mem_cons_of_mem a hb))
  unfold budgetedSourceFreeCoefficient
  rw [hp, mul_one]

def budgetedSourceSmallProjectionConstant (C : ℝ) (a : BudgetedSourceLetter d)
    (as : List (BudgetedSourceLetter d)) : ℝ :=
  smallPrefixTraceBudget a.weight.bound
    (a.weight.commutatorBound + C * a.weight.bound) (as.map (fun x => x.weight.letter))

theorem budgetedSourceSmallProjectionConstant_nonneg {C : ℝ} (hC : 0 ≤ C)
    (a : BudgetedSourceLetter d) (as : List (BudgetedSourceLetter d)) :
    0 ≤ budgetedSourceSmallProjectionConstant C a as :=
  smallPrefixTraceBudget_nonneg a.weight.bound.coe_nonneg
    (add_nonneg a.weight.commutatorBound.coe_nonneg (mul_nonneg hC a.weight.bound.coe_nonneg)) _

set_option maxHeartbeats 800000 in
theorem smallMultiplier_budgetedSourceProjectionTrace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {η : ℝ} (hη : 0 < η) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, ‖m.symbol ξ‖ ≤ η) (D : ℝ≥0)
    (hmc : IsHilbertSchmidt (positionCommutator Ω m))
    (hcnm : hilbertSchmidtNorm (positionCommutator Ω m) ≤
      η * D * Real.sqrt (relativeHeatMass Ω hfinite))
    (v : ℝ) (C : CompactRadialProfile)
    (a b : BudgetedSourceLetter d) (as : List (BudgetedSourceLetter d))
    (hC : ∀ q ∈ a :: b :: as, ∀ ξ, (C.symbol v).symbol ξ * q.weight.symbol.symbol ξ =
      q.weight.symbol.symbol ξ)
    (hc : ∀ q ∈ a :: b :: as,
      ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite) q.weight.letter)
    (hk : ∀ q ∈ a :: b :: as, q.kind = .position)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    ‖budgetedSourceMarkedRelativeTrace Ω τ hτ m (a :: b :: as)‖ ≤
      η * budgetedSourceSmallProjectionConstant D a (b :: as) * relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let M := m.operator volume * a.weight.symbol.operator volume
  let ls := (b :: as).map (fun x => x.weight.letter)
  let n := boundedSymbolMul m (budgetedSourceFreeSymbol (a :: b :: as))
  have ha := hc a List.mem_cons_self
  have hprod := smallMultiplier_mul_controls P (m.operator volume)
    (a.weight.symbol.operator volume) hη.le zero_le_one a.weight.bound.coe_nonneg
    (by simpa only [mul_one] using m.norm_operator_le_of_small_symbol hη hm)
    hmc hcnm ha.1 ha.2.1 ha.2.2
  have hls : ∀ u ∈ ls, ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    exact hc q (List.mem_cons_of_mem a hq)
  let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) (v + C.radius)
  have hs : ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ → n.symbol ξ = 0 := by
    intro ξ hξ
    change m.symbol ξ * (budgetedSourceFreeSymbol (a :: b :: as)).symbol ξ = 0
    rw [budgetedSourceFreeSymbol_supported v C _ (List.cons_ne_nil _ _) hC le_rfl ξ hξ, mul_zero]
  have hfree := supported_positionMultiplier_trace Ω hfinite R n hs
    (boundedSymbol_norm_sq_integrable_of_support n R (by
      intro ξ hξ; apply hs ξ
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ))
  have heFree : M * projectionFreeProduct ls = n.operator volume := by
    dsimp only [M, n, budgetedSourceFreeSymbol]
    rw [boundedSymbolMul_operator]
    change _ = m.operator volume *
      (boundedSymbolMul a.weight.boundedSymbol (budgetedSourceFreeSymbol (b :: as))).operator volume
    rw [boundedSymbolMul_operator, BudgetedSymbol.boundedSymbol_operator,
      budgetedSourceFreeSymbol_operator, mul_assoc]
  have hD : 0 ≤ (a.weight.commutatorBound : ℝ) + D * a.weight.bound :=
    add_nonneg a.weight.commutatorBound.coe_nonneg (mul_nonneg D.coe_nonneg a.weight.bound.coe_nonneg)
  have h := smallMultiplier_projectionWord_relativeTrace P
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) hη.le a.weight.bound.coe_nonneg hD M
    (by simpa only [one_mul] using hprod.1) hprod.2.1
    (by simpa only [one_mul, BudgetedSymbol.letter, M] using hprod.2.2) ls hls
    (by rw [heFree]; exact hfree.1)
  have heWord : P * M * projectionWord P ls =
      P * (m.operator volume * budgetedSourceWordOperator Ω τ hτ (a :: b :: as)) := by
    rw [budgetedSourceProjectionWord_eq Ω τ hτ (b :: as)
      (fun q hq => hk q (List.mem_cons_of_mem a hq))]
    simp only [M, budgetedSourceWordOperator, List.map_cons, List.prod_cons,
      BudgetedSourceLetter.operator, hk a List.mem_cons_self, RadialKernelKind.operator, P, mul_assoc]
  have hclass := (budgetedSourceWordOperator_isTraceClass Ω hfinite v τ hτ C a b as hC).comp_left
    (m.operator volume)
  have heTrace : operatorTrace (P * M * projectionWord P ls) =
      operatorTrace (m.operator volume * budgetedSourceWordOperator Ω τ hτ (a :: b :: as)) := by
    rw [heWord]
    have hcyc := operatorTrace_cyclic hclass P
    change operatorTrace (P * (m.operator volume * budgetedSourceWordOperator Ω τ hτ _)) =
      operatorTrace ((m.operator volume * budgetedSourceWordOperator Ω τ hτ _) * P) at hcyc
    rw [mul_assoc, budgetedSourceProjectionWord_right Ω τ hτ _ (List.cons_ne_nil _ _) hk] at hcyc
    exact hcyc
  rw [heTrace, heFree, hfree.2] at h
  unfold budgetedSourceMarkedRelativeTrace
  rw [budgetedSourceFreeCoefficient_all_position Ω _ hk]
  exact h.2

end HighDimensionalNeumannPolya
