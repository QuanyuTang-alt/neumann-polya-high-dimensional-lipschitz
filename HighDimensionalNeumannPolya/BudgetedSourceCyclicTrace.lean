module

public import HighDimensionalNeumannPolya.BudgetedSourceUniformTrace

/-!
Trace class and cyclic rotation of actual compact source words. Every
coefficient uses the same fixed support cutoff, including the marked vertex.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem budgetedSourceWordOperator_isTraceClass_of_length (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) (hn : 2 ≤ as.length)
    (hC : ∀ a ∈ as, ∀ ξ, (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ =
      a.weight.symbol.symbol ξ) :
    IsTraceClass (budgetedSourceWordOperator Ω τ hτ as) := by
  cases as with
  | nil => simp only [List.length_nil] at hn; omega
  | cons a as =>
    cases as with
    | nil => simp only [List.length_cons, List.length_nil] at hn; omega
    | cons b as => exact budgetedSourceWordOperator_isTraceClass Ω hfinite v τ hτ C a b as hC

theorem BudgetedSourceLetter.compactOperator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile) (a : BudgetedSourceLetter d)
    (hC : ∀ ξ, (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ = a.weight.symbol.symbol ξ) :
    IsTraceClass (a.operator Ω τ hτ * (C.symbol v).operator volume) := by
  let c := (C.symbol (d := d) v).operator volume
  have he : a.weight.symbol.operator volume * c = a.weight.symbol.operator volume := by
    rw [boundedSymbol_operator_mul_comm volume a.weight.symbol (C.symbol v),
      ← boundedSymbolMul_operator]
    exact BoundedSymbol.operator_eq_of_symbol_eq _ volume _ hC
  let s : SupportedRadialEdge := ⟨a.kind, C, C⟩
  have hc : IsTraceClass (c * a.kind.operator Ω τ hτ * c) :=
    s.isTraceClass Ω hfinite ⟨le_rfl, le_rfl⟩ hτ
  have h := hc.comp_left (a.weight.symbol.operator volume)
  simp only [← ContinuousLinearMap.mul_def] at h
  have ht : a.weight.symbol.operator volume * (c * a.kind.operator Ω τ hτ * c) =
      a.operator Ω τ hτ * c := by
    rw [← mul_assoc, ← mul_assoc, he]
    rfl
  exact ht ▸ h

theorem budgetedSourceCompactWordOperator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) (hne : as ≠ [])
    (hC : ∀ a ∈ as, ∀ ξ, (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ =
      a.weight.symbol.symbol ξ) :
    IsTraceClass (budgetedSourceCompactWordOperator Ω v τ hτ C as) := by
  cases as with
  | nil => exact (hne rfl).elim
  | cons a as =>
    exact (a.compactOperator_isTraceClass Ω hfinite v τ hτ C
      (hC a List.mem_cons_self)).comp_right
        (budgetedSourceCompactWordOperator Ω v τ hτ C as)

theorem budgetedSourceCompactTrace_rotate_mark (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (before after : List (BudgetedSourceLetter d)) (ha : after ≠ [])
    (hC : ∀ a ∈ after, ∀ ξ, (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ =
      a.weight.symbol.symbol ξ) (m : BoundedSymbol (Point d)) :
    operatorTrace (budgetedSourceCompactWordOperator Ω v τ hτ C before *
      m.operator volume * budgetedSourceCompactWordOperator Ω v τ hτ C after) =
    operatorTrace (m.operator volume *
      budgetedSourceCompactWordOperator Ω v τ hτ C (after ++ before)) := by
  have hc : IsTraceClass (m.operator volume *
      budgetedSourceCompactWordOperator Ω v τ hτ C after) :=
    (budgetedSourceCompactWordOperator_isTraceClass Ω hfinite v τ hτ C after ha hC).comp_left _
  have h := operatorTrace_cyclic hc (budgetedSourceCompactWordOperator Ω v τ hτ C before)
  change operatorTrace (budgetedSourceCompactWordOperator Ω v τ hτ C before *
    (m.operator volume * budgetedSourceCompactWordOperator Ω v τ hτ C after)) =
    operatorTrace ((m.operator volume * budgetedSourceCompactWordOperator Ω v τ hτ C after) *
      budgetedSourceCompactWordOperator Ω v τ hτ C before) at h
  rw [budgetedSourceCompactWordOperator_append]
  simpa only [mul_assoc] using h

def budgetedSourceRelativeTrace (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (as : List (BudgetedSourceLetter d)) : ℂ :=
  operatorTrace (budgetedSourceWordOperator Ω τ hτ as) -
    budgetedSourceFreeCoefficient Ω as * ∫ ξ, (budgetedSourceFreeSymbol as).symbol ξ

theorem budgetedSourceRelativeTrace_eq_marked_one (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (as : List (BudgetedSourceLetter d)) :
    budgetedSourceRelativeTrace Ω τ hτ as =
      budgetedSourceMarkedRelativeTrace Ω τ hτ boundedSymbolOne as := by
  unfold budgetedSourceRelativeTrace budgetedSourceMarkedRelativeTrace
  rw [boundedSymbolOne_operator, one_mul]
  simp only [boundedSymbolOne, one_mul]

theorem budgetedSourceCompactWordOperator_trace_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) (hn : 2 ≤ as.length)
    (hC : ∀ a ∈ as, ∀ ξ, (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ =
      a.weight.symbol.symbol ξ) :
    operatorTrace (budgetedSourceCompactWordOperator Ω v τ hτ C as) =
      operatorTrace (budgetedSourceWordOperator Ω τ hτ as) := by
  have h := budgetedSourceCompactWordOperator_marked_trace_eq_of_length
    Ω hfinite v τ hτ C as hn hC boundedSymbolOne
  rw [boundedSymbolOne_operator, one_mul, one_mul] at h
  exact h

def BudgetedSourceLetter.mark (a : BudgetedSourceLetter d) (m : BoundedSymbol (Point d)) :
    BudgetedSourceLetter d :=
  ⟨⟨boundedSymbolMul m a.weight.symbol, m.bound * a.weight.bound,
    fun ξ => (norm_mul_le _ _).trans (mul_le_mul (m.norm_le ξ) (a.weight.norm_le ξ)
      (norm_nonneg _) m.bound.coe_nonneg), 0⟩, a.kind⟩

theorem BudgetedSourceLetter.mark_operator (a : BudgetedSourceLetter d)
    (m : BoundedSymbol (Point d)) (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ) :
    (a.mark m).operator Ω τ hτ = m.operator volume * a.operator Ω τ hτ := by
  simp only [BudgetedSourceLetter.mark, BudgetedSourceLetter.operator,
    boundedSymbolMul_operator, mul_assoc]

theorem BudgetedSourceLetter.mark_cutoff (a : BudgetedSourceLetter d)
    (m : BoundedSymbol (Point d)) (C : CompactRadialProfile) (v : ℝ)
    (hC : ∀ ξ, (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ = a.weight.symbol.symbol ξ) :
    ∀ ξ, (C.symbol v).symbol ξ * (a.mark m).weight.symbol.symbol ξ =
      (a.mark m).weight.symbol.symbol ξ := by
  intro ξ
  change (C.symbol v).symbol ξ * (m.symbol ξ * a.weight.symbol.symbol ξ) = _
  rw [mul_left_comm, hC]
  rfl

theorem budgetedSourceCompactWordOperator_mark_vertex (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (before after : List (BudgetedSourceLetter d)) (a : BudgetedSourceLetter d)
    (m : BoundedSymbol (Point d)) :
    budgetedSourceCompactWordOperator Ω v τ hτ C (before ++ a.mark m :: after) =
      budgetedSourceCompactWordOperator Ω v τ hτ C before * m.operator volume *
        budgetedSourceCompactWordOperator Ω v τ hτ C (a :: after) := by
  rw [budgetedSourceCompactWordOperator_append]
  simp only [budgetedSourceCompactWordOperator, List.map_cons, List.prod_cons,
    BudgetedSourceLetter.mark_operator, mul_assoc]

theorem budgetedSourceMarkedTrace_rotate (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (before after : List (BudgetedSourceLetter d)) (a : BudgetedSourceLetter d)
    (hn : 2 ≤ (before ++ a :: after).length)
    (hC : ∀ b ∈ before ++ a :: after, ∀ ξ,
      (C.symbol v).symbol ξ * b.weight.symbol.symbol ξ = b.weight.symbol.symbol ξ)
    (m : BoundedSymbol (Point d)) :
    operatorTrace (budgetedSourceWordOperator Ω τ hτ (before ++ a.mark m :: after)) =
      operatorTrace (m.operator volume *
        budgetedSourceWordOperator Ω τ hτ (a :: (after ++ before))) := by
  have hCm : ∀ b ∈ before ++ a.mark m :: after, ∀ ξ,
      (C.symbol v).symbol ξ * b.weight.symbol.symbol ξ = b.weight.symbol.symbol ξ := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hC b (List.mem_append_left _ hb)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact a.mark_cutoff m C v (hC a (List.mem_append_right _ List.mem_cons_self))
      · exact hC b (List.mem_append_right _ (List.mem_cons_of_mem a hb))
  have hn' : 2 ≤ (before ++ a.mark m :: after).length := by
    simpa only [List.length_append, List.length_cons] using hn
  have hnrot : 2 ≤ (a :: (after ++ before)).length := by
    simp only [List.length_append, List.length_cons] at hn ⊢
    omega
  have hCrot : ∀ b ∈ a :: (after ++ before), ∀ ξ,
      (C.symbol v).symbol ξ * b.weight.symbol.symbol ξ = b.weight.symbol.symbol ξ := by
    intro b hb
    apply hC b
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_append_right _ List.mem_cons_self
    · rcases List.mem_append.mp hb with hb | hb
      · exact List.mem_append_right _ (List.mem_cons_of_mem a hb)
      · exact List.mem_append_left _ hb
  rw [← budgetedSourceCompactWordOperator_trace_eq Ω hfinite v τ hτ C _ hn' hCm,
    budgetedSourceCompactWordOperator_mark_vertex,
    budgetedSourceCompactTrace_rotate_mark Ω hfinite v τ hτ C before (a :: after)
      (List.cons_ne_nil _ _) (fun b hb => hC b (List.mem_append_right _ hb)) m]
  change operatorTrace (m.operator volume *
    budgetedSourceCompactWordOperator Ω v τ hτ C (a :: (after ++ before))) = _
  exact budgetedSourceCompactWordOperator_marked_trace_eq_of_length
    Ω hfinite v τ hτ C _ hnrot hCrot m

theorem budgetedSourceMarkedFree_rotate (before after : List (BudgetedSourceLetter d))
    (a : BudgetedSourceLetter d) (m : BoundedSymbol (Point d)) (ξ : Point d) :
    (budgetedSourceFreeSymbol (before ++ a.mark m :: after)).symbol ξ =
      m.symbol ξ * (budgetedSourceFreeSymbol (a :: (after ++ before))).symbol ξ := by
  simp only [budgetedSourceFreeSymbol, boundedSymbolProduct_symbol, List.map_map,
    Function.comp_def, BudgetedSymbol.boundedSymbol, List.map_append,
    List.prod_append, List.map_cons, List.prod_cons, BudgetedSourceLetter.mark, boundedSymbolMul]
  ring

theorem budgetedSourceMarkedFreeCoefficient_rotate (Ω : Opens (Point d))
    (before after : List (BudgetedSourceLetter d)) (a : BudgetedSourceLetter d)
    (m : BoundedSymbol (Point d)) :
    budgetedSourceFreeCoefficient Ω (before ++ a.mark m :: after) =
      budgetedSourceFreeCoefficient Ω (a :: (after ++ before)) := by
  simp only [budgetedSourceFreeCoefficient, List.map_append, List.prod_append,
    List.map_cons, List.prod_cons, BudgetedSourceLetter.mark]
  ring

theorem budgetedSourceRelativeTrace_mark_rotate (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (before after : List (BudgetedSourceLetter d)) (a : BudgetedSourceLetter d)
    (hn : 2 ≤ (before ++ a :: after).length)
    (hC : ∀ b ∈ before ++ a :: after, ∀ ξ,
      (C.symbol v).symbol ξ * b.weight.symbol.symbol ξ = b.weight.symbol.symbol ξ)
    (m : BoundedSymbol (Point d)) :
    budgetedSourceRelativeTrace Ω τ hτ (before ++ a.mark m :: after) =
      budgetedSourceMarkedRelativeTrace Ω τ hτ m (a :: (after ++ before)) := by
  unfold budgetedSourceRelativeTrace budgetedSourceMarkedRelativeTrace
  rw [budgetedSourceMarkedTrace_rotate Ω hfinite v τ hτ C before after a hn hC m,
    budgetedSourceMarkedFreeCoefficient_rotate]
  simp_rw [budgetedSourceMarkedFree_rotate]

end HighDimensionalNeumannPolya
