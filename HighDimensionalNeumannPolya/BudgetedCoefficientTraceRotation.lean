module

public import HighDimensionalNeumannPolya.BudgetedCoefficientTraceSum

/-!
Each literal coefficient-difference summand rotates to the actual marked
relative source trace. The anchor is fixed from original radial support;
its multiplier acts identically on the difference.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem budgetedSourceRelativeTrace_vertex_congr (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (before after : List (BudgetedSourceLetter d))
    (a b : BudgetedSourceLetter d)
    (hs : ∀ ξ, a.weight.symbol.symbol ξ = b.weight.symbol.symbol ξ) (hk : a.kind = b.kind) :
    budgetedSourceRelativeTrace Ω τ hτ (before ++ a :: after) =
      budgetedSourceRelativeTrace Ω τ hτ (before ++ b :: after) := by
  have he : a.operator Ω τ hτ = b.operator Ω τ hτ := by
    unfold BudgetedSourceLetter.operator
    rw [BoundedSymbol.operator_eq_of_symbol_eq _ volume _ hs, hk]
  have hop : budgetedSourceWordOperator Ω τ hτ (before ++ a :: after) =
      budgetedSourceWordOperator Ω τ hτ (before ++ b :: after) := by
    simp only [budgetedSourceWordOperator, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, he]
  have hfree : ∀ ξ, (budgetedSourceFreeSymbol (before ++ a :: after)).symbol ξ =
      (budgetedSourceFreeSymbol (before ++ b :: after)).symbol ξ := by
    intro ξ
    simp only [budgetedSourceFreeSymbol, boundedSymbolProduct_symbol, List.map_map,
      Function.comp_def, BudgetedSymbol.boundedSymbol, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, hs ξ]
  have hc : budgetedSourceFreeCoefficient Ω (before ++ a :: after) =
      budgetedSourceFreeCoefficient Ω (before ++ b :: after) := by
    simp only [budgetedSourceFreeCoefficient, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, hk]
  unfold budgetedSourceRelativeTrace
  rw [hop, hc]
  simp_rw [hfree]

def coefficientTraceAnchor (A : CompactRadialProfile) (v T : ℝ)
    (k : RadialKernelKind) : BudgetedSourceLetter d := ⟨A.budgetedSymbol v T, k⟩

def coefficientContextAnchoredWord (A : CompactRadialProfile) (v T : ℝ)
    (c : List (BudgetedCoefficientReplacement d) × BudgetedCoefficientReplacement d ×
      List (BudgetedCoefficientReplacement d)) : List (BudgetedSourceLetter d) :=
  coefficientTraceAnchor A v T c.2.1.budget.kind ::
    (c.2.2.map BudgetedCoefficientReplacement.originalLetter ++
      c.1.map BudgetedCoefficientReplacement.approximationLetter)

theorem coefficientContextTrace_rotation (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v T : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (A C : CompactRadialProfile)
    (c : List (BudgetedCoefficientReplacement d) × BudgetedCoefficientReplacement d ×
      List (BudgetedCoefficientReplacement d))
    (hn : 2 ≤ (c.1 ++ c.2.1 :: c.2.2).length)
    (hC : ∀ a ∈ c.1 ++ c.2.1 :: c.2.2, ∀ ξ,
      (C.symbol v).symbol ξ * a.original.symbol ξ = a.original.symbol ξ ∧
      (C.symbol v).symbol ξ * a.approximation.symbol ξ = a.approximation.symbol ξ)
    (hAC : ∀ ξ : Point d, (C.symbol v).symbol ξ * (A.symbol v).symbol ξ = (A.symbol v).symbol ξ)
    (hAm : ∀ ξ, c.2.1.errorSymbol.symbol ξ * (A.symbol v).symbol ξ =
      c.2.1.errorSymbol.symbol ξ) :
    budgetedSourceRelativeTrace Ω τ hτ (coefficientContextErrorWord c) =
      budgetedSourceMarkedRelativeTrace Ω τ hτ c.2.1.errorSymbol
        (coefficientContextAnchoredWord A v T c) := by
  let a : BudgetedSourceLetter d := coefficientTraceAnchor A v T c.2.1.budget.kind
  let bs := c.1.map BudgetedCoefficientReplacement.approximationLetter
  let cs := c.2.2.map BudgetedCoefficientReplacement.originalLetter
  have hna : 2 ≤ (bs ++ a :: cs).length := by
    simpa only [bs, cs, List.length_append, List.length_cons, List.length_map] using hn
  have hCa : ∀ b ∈ bs ++ a :: cs, ∀ ξ,
      (C.symbol v).symbol ξ * b.weight.symbol.symbol ξ = b.weight.symbol.symbol ξ := by
    intro b hb ξ
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      exact (hC q (List.mem_append_left _ hq) ξ).2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact hAC ξ
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
        exact (hC q (List.mem_append_right _ (List.mem_cons_of_mem c.2.1 hq)) ξ).1
  have he : ∀ ξ, c.2.1.errorLetter.weight.symbol.symbol ξ =
      (a.mark c.2.1.errorSymbol).weight.symbol.symbol ξ := by
    intro ξ
    change c.2.1.errorSymbol.symbol ξ = c.2.1.errorSymbol.symbol ξ * (A.symbol v).symbol ξ
    exact (hAm ξ).symm
  rw [show coefficientContextErrorWord c = bs ++ c.2.1.errorLetter :: cs from rfl,
    budgetedSourceRelativeTrace_vertex_congr Ω τ hτ bs cs c.2.1.errorLetter
      (a.mark c.2.1.errorSymbol) he rfl,
    budgetedSourceRelativeTrace_mark_rotate Ω hfinite v τ hτ C bs cs a hna hCa]
  rfl

def coefficientContextSourceBudgets (A : CompactRadialProfile) (T : ℝ)
    (c : List CoefficientApproximationBudget × CoefficientApproximationBudget ×
      List CoefficientApproximationBudget) : List SourceCoefficientBudget :=
  ⟨A.bound, A.commutatorBound T, c.2.1.kind⟩ ::
    (c.2.2.map CoefficientApproximationBudget.sourceBudget ++
      c.1.map CoefficientApproximationBudget.sourceBudget)

theorem coefficientContextAnchoredWord_budgets (A : CompactRadialProfile) (v T : ℝ)
    (c : List (BudgetedCoefficientReplacement d) × BudgetedCoefficientReplacement d ×
      List (BudgetedCoefficientReplacement d)) :
    (coefficientContextAnchoredWord A v T c).map BudgetedSourceLetter.budget =
      coefficientContextSourceBudgets A T
        (c.1.map BudgetedCoefficientReplacement.budget, c.2.1.budget,
          c.2.2.map BudgetedCoefficientReplacement.budget) := by
  simp only [coefficientContextAnchoredWord, coefficientContextSourceBudgets,
    coefficientTraceAnchor, CompactRadialProfile.budgetedSymbol, BudgetedSourceLetter.budget,
    BudgetedCoefficientReplacement.originalLetter, BudgetedCoefficientReplacement.approximationLetter,
    CoefficientApproximationBudget.sourceBudget, List.map_cons, List.map_append, List.map_map,
    Function.comp_def]

end HighDimensionalNeumannPolya
