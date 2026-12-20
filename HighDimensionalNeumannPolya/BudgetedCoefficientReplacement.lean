module

public import HighDimensionalNeumannPolya.BudgetedSourceCyclicTrace
public import HighDimensionalNeumannPolya.FiniteCoefficientContexts

/-!
Actual coefficient replacements share fixed scalar budgets. Their literal
telescoping terms are source words with exactly one difference coefficient.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

structure CoefficientApproximationBudget where
  bound : ℝ≥0
  commutatorBound : ℝ≥0
  errorCommutatorBound : ℝ≥0
  kind : RadialKernelKind

def CoefficientApproximationBudget.sourceBudget (a : CoefficientApproximationBudget) :
    SourceCoefficientBudget := ⟨a.bound, a.commutatorBound, a.kind⟩

structure BudgetedCoefficientReplacement (d : ℕ) where
  original : BoundedSymbol (NeumannProduct.Point d)
  approximation : BoundedSymbol (NeumannProduct.Point d)
  budget : CoefficientApproximationBudget
  original_norm_le : ∀ ξ, ‖original.symbol ξ‖ ≤ budget.bound
  approximation_norm_le : ∀ ξ, ‖approximation.symbol ξ‖ ≤ budget.bound

variable {d : ℕ}

def BudgetedCoefficientReplacement.originalLetter (a : BudgetedCoefficientReplacement d) :
    BudgetedSourceLetter d :=
  ⟨⟨a.original, a.budget.bound, a.original_norm_le, a.budget.commutatorBound⟩, a.budget.kind⟩

def BudgetedCoefficientReplacement.approximationLetter (a : BudgetedCoefficientReplacement d) :
    BudgetedSourceLetter d :=
  ⟨⟨a.approximation, a.budget.bound, a.approximation_norm_le, a.budget.commutatorBound⟩, a.budget.kind⟩

def BudgetedCoefficientReplacement.errorSymbol (a : BudgetedCoefficientReplacement d) :
    BoundedSymbol (Point d) := boundedSymbolSub a.approximation a.original

def BudgetedCoefficientReplacement.errorLetter (a : BudgetedCoefficientReplacement d) :
    BudgetedSourceLetter d :=
  ⟨⟨a.errorSymbol, a.budget.bound + a.budget.bound,
    fun ξ => (norm_sub_le _ _).trans
      (add_le_add (a.approximation_norm_le ξ) (a.original_norm_le ξ)), 0⟩, a.budget.kind⟩

theorem BudgetedCoefficientReplacement.errorLetter_operator
    (a : BudgetedCoefficientReplacement d) (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ) :
    a.errorLetter.operator Ω τ hτ =
      a.approximationLetter.operator Ω τ hτ - a.originalLetter.operator Ω τ hτ := by
  simp only [BudgetedCoefficientReplacement.errorLetter, BudgetedCoefficientReplacement.errorSymbol,
    BudgetedCoefficientReplacement.approximationLetter, BudgetedCoefficientReplacement.originalLetter,
    BudgetedSourceLetter.operator, boundedSymbolSub_operator, sub_mul]

theorem BudgetedCoefficientReplacement.letters_budget (a : BudgetedCoefficientReplacement d) :
    a.originalLetter.budget = a.budget.sourceBudget ∧
      a.approximationLetter.budget = a.budget.sourceBudget := ⟨rfl, rfl⟩

def coefficientContextErrorWord
    (c : List (BudgetedCoefficientReplacement d) × BudgetedCoefficientReplacement d ×
      List (BudgetedCoefficientReplacement d)) : List (BudgetedSourceLetter d) :=
  c.1.map BudgetedCoefficientReplacement.approximationLetter ++
    c.2.1.errorLetter :: c.2.2.map BudgetedCoefficientReplacement.originalLetter

def coefficientContextOperator (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (c : List (BudgetedCoefficientReplacement d) × BudgetedCoefficientReplacement d ×
      List (BudgetedCoefficientReplacement d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  coefficientContextTerm
    (fun a => a.approximationLetter.operator Ω τ hτ)
    (fun a => a.originalLetter.operator Ω τ hτ) c

def coefficientContextFreeValue
    (c : List (BudgetedCoefficientReplacement d) × BudgetedCoefficientReplacement d ×
      List (BudgetedCoefficientReplacement d)) (ξ : Point d) : ℂ :=
  coefficientContextTerm (fun a => a.approximation.symbol ξ) (fun a => a.original.symbol ξ) c

theorem coefficientContextErrorWord_operator (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ)
    (c : List (BudgetedCoefficientReplacement d) × BudgetedCoefficientReplacement d ×
      List (BudgetedCoefficientReplacement d)) :
    budgetedSourceWordOperator Ω τ hτ (coefficientContextErrorWord c) =
      coefficientContextOperator Ω τ hτ c := by
  simp only [coefficientContextErrorWord, budgetedSourceWordOperator, List.map_append,
    List.prod_append, List.map_cons, List.prod_cons, List.map_map, Function.comp_def,
    BudgetedCoefficientReplacement.errorLetter_operator, coefficientContextOperator,
    coefficientContextTerm, mul_assoc]

theorem coefficientContextErrorWord_freeValue
    (c : List (BudgetedCoefficientReplacement d) × BudgetedCoefficientReplacement d ×
      List (BudgetedCoefficientReplacement d)) (ξ : Point d) :
    (budgetedSourceFreeSymbol (coefficientContextErrorWord c)).symbol ξ =
      coefficientContextFreeValue c ξ := by
  simp only [budgetedSourceFreeSymbol, boundedSymbolProduct_symbol, coefficientContextErrorWord,
    List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_map,
    Function.comp_def, BudgetedSymbol.boundedSymbol, BudgetedCoefficientReplacement.errorLetter,
    BudgetedCoefficientReplacement.errorSymbol, boundedSymbolSub, coefficientContextFreeValue,
    coefficientContextTerm, BudgetedCoefficientReplacement.originalLetter,
    BudgetedCoefficientReplacement.approximationLetter, mul_assoc]

theorem coefficientContextErrorWord_length
    (c : List (BudgetedCoefficientReplacement d) × BudgetedCoefficientReplacement d ×
      List (BudgetedCoefficientReplacement d)) :
    (coefficientContextErrorWord c).length = (c.1 ++ c.2.1 :: c.2.2).length := by
  simp only [coefficientContextErrorWord, List.length_append, List.length_cons, List.length_map]

theorem coefficientContextErrorWord_cutoff (C : CompactRadialProfile) (v : ℝ)
    (c : List (BudgetedCoefficientReplacement d) × BudgetedCoefficientReplacement d ×
      List (BudgetedCoefficientReplacement d))
    (hC : ∀ a ∈ c.1 ++ c.2.1 :: c.2.2, ∀ ξ,
      (C.symbol v).symbol ξ * a.original.symbol ξ = a.original.symbol ξ ∧
      (C.symbol v).symbol ξ * a.approximation.symbol ξ = a.approximation.symbol ξ) :
    ∀ a ∈ coefficientContextErrorWord c, ∀ ξ,
      (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ = a.weight.symbol.symbol ξ := by
  intro a ha ξ
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (hC b (List.mem_append_left _ hb) ξ).2
  · rcases List.mem_cons.mp ha with rfl | ha
    · change (C.symbol v).symbol ξ * (c.2.1.approximation.symbol ξ - c.2.1.original.symbol ξ) =
        c.2.1.approximation.symbol ξ - c.2.1.original.symbol ξ
      rw [mul_sub, (hC c.2.1 (List.mem_append_right _ List.mem_cons_self) ξ).1,
        (hC c.2.1 (List.mem_append_right _ List.mem_cons_self) ξ).2]
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (hC b (List.mem_append_right _ (List.mem_cons_of_mem c.2.1 hb)) ξ).1

theorem coefficientContextErrorWord_freeCoefficient (Ω : Opens (Point d))
    (c : List (BudgetedCoefficientReplacement d) × BudgetedCoefficientReplacement d ×
      List (BudgetedCoefficientReplacement d)) :
    budgetedSourceFreeCoefficient Ω (coefficientContextErrorWord c) =
      budgetedSourceFreeCoefficient Ω
        ((c.1 ++ c.2.1 :: c.2.2).map BudgetedCoefficientReplacement.originalLetter) := by
  simp only [budgetedSourceFreeCoefficient, coefficientContextErrorWord, List.map_append,
    List.map_cons, List.map_map, Function.comp_def, BudgetedCoefficientReplacement.errorLetter,
    BudgetedCoefficientReplacement.originalLetter, BudgetedCoefficientReplacement.approximationLetter]

end HighDimensionalNeumannPolya
