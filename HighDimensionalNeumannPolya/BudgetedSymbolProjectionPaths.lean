module

public import HighDimensionalNeumannPolya.ProjectionPathConcatenation
public import HighDimensionalNeumannPolya.SmallSymbolNormalization

/-!
Actual momentum symbols with an explicit, proved value budget. Changing the
budget preserves every symbol value and its operator. Literal projection
paths therefore have scalar budgets independent of how a symbol is presented.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

structure BudgetedSymbol (d : ℕ) where
  symbol : BoundedSymbol (NeumannProduct.Point d)
  bound : ℝ≥0
  norm_le : ∀ ξ, ‖symbol.symbol ξ‖ ≤ bound
  commutatorBound : ℝ≥0

def BudgetedSymbol.boundedSymbol (a : BudgetedSymbol d) : BoundedSymbol (Point d) where
  symbol := a.symbol.symbol
  measurable := a.symbol.measurable
  bound := a.bound
  norm_le := a.norm_le

theorem BudgetedSymbol.boundedSymbol_operator (a : BudgetedSymbol d) :
    a.boundedSymbol.operator volume = a.symbol.operator volume :=
  BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun _ => rfl)

def BudgetedSymbol.letter (a : BudgetedSymbol d) : ProjectionLetter (FreeL2 d) where
  operator := a.symbol.operator volume
  bound := a.bound
  commutatorBound := a.commutatorBound

theorem BudgetedSymbol.norm_operator_le (a : BudgetedSymbol d) :
    ‖a.symbol.operator volume‖ ≤ a.bound := by
  rw [← a.boundedSymbol_operator]
  exact a.boundedSymbol.norm_operator_le volume

theorem BudgetedSymbol.letter_controlled (Ω : Opens (Point d)) (B : ℝ)
    (a : BudgetedSymbol d)
    (hc : IsHilbertSchmidt (positionCommutator Ω a.symbol))
    (hnc : hilbertSchmidtNorm (positionCommutator Ω a.symbol) ≤
      a.commutatorBound * Real.sqrt B) :
    ProjectionLetterControlled (positionProjection Ω) B a.letter :=
  ⟨a.norm_operator_le, hc, hnc⟩

inductive SymbolProjectionPathFactor (d : ℕ)
  | multiplier (a : BudgetedSymbol d)
  | projection

def symbolProjectionPath : List (SymbolProjectionPathFactor d) →
    List (ProjectionPathFactor (FreeL2 d))
  | [] => []
  | .multiplier a :: as => .letter a.letter :: symbolProjectionPath as
  | .projection :: as => .projection :: symbolProjectionPath as

def symbolProjectionPathFreeSymbol : List (SymbolProjectionPathFactor d) →
    BoundedSymbol (Point d)
  | [] => boundedSymbolOne
  | .multiplier a :: as => boundedSymbolMul a.boundedSymbol (symbolProjectionPathFreeSymbol as)
  | .projection :: as => symbolProjectionPathFreeSymbol as

theorem symbolProjectionPath_append (as bs : List (SymbolProjectionPathFactor d)) :
    symbolProjectionPath (as ++ bs) = symbolProjectionPath as ++ symbolProjectionPath bs := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp only [List.cons_append, symbolProjectionPath, ih]

theorem symbolProjectionPathFreeSymbol_operator (as : List (SymbolProjectionPathFactor d)) :
    (symbolProjectionPathFreeSymbol as).operator volume =
      projectionPathFreeProduct (symbolProjectionPath as) := by
  induction as with
  | nil => exact boundedSymbolOne_operator volume
  | cons a as ih =>
    cases a with
    | multiplier a =>
      simp only [symbolProjectionPathFreeSymbol, boundedSymbolMul_operator,
        BudgetedSymbol.boundedSymbol_operator, ih, symbolProjectionPath,
        projectionPathFreeProduct, BudgetedSymbol.letter]
    | projection => exact ih

theorem symbolProjectionPathFreeSymbol_bound (as : List (SymbolProjectionPathFactor d)) :
    ((symbolProjectionPathFreeSymbol as).bound : ℝ) =
      projectionPathProductBudget (symbolProjectionPath as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | multiplier a =>
      change ((a.bound * (symbolProjectionPathFreeSymbol as).bound : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_mul, ih]
      rfl
    | projection => exact ih

def SymbolProjectionPathControlled (Ω : Opens (Point d)) (B : ℝ) :
    SymbolProjectionPathFactor d → Prop
  | .multiplier a => IsHilbertSchmidt (positionCommutator Ω a.symbol) ∧
      hilbertSchmidtNorm (positionCommutator Ω a.symbol) ≤ a.commutatorBound * Real.sqrt B
  | .projection => True

theorem symbolProjectionPath_controlled (Ω : Opens (Point d)) (B : ℝ)
    (as : List (SymbolProjectionPathFactor d))
    (hc : ∀ a ∈ as, SymbolProjectionPathControlled Ω B a) :
    ∀ a ∈ symbolProjectionPath as, ProjectionPathControlled (positionProjection Ω) B a := by
  induction as with
  | nil => simp only [symbolProjectionPath, List.not_mem_nil, false_implies, implies_true]
  | cons a as ih =>
    have ht := ih (fun b hb => hc b (List.mem_cons_of_mem a hb))
    cases a with
    | multiplier a =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h := hc (.multiplier a) List.mem_cons_self
        exact a.letter_controlled Ω B h.1 h.2
      · exact ht b hb
    | projection =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · trivial
      · exact ht b hb

def budgetedPathMarkedCommutator (C : ℝ) (as bs : List (SymbolProjectionPathFactor d)) : ℝ :=
  projectionPathProductBudget (symbolProjectionPath as) *
      (projectionPathCommutatorBudget (symbolProjectionPath bs) +
        C * projectionPathProductBudget (symbolProjectionPath bs)) +
    projectionPathCommutatorBudget (symbolProjectionPath as) *
      projectionPathProductBudget (symbolProjectionPath bs)

theorem budgetedPathMarkedCommutator_nonneg {C : ℝ} (hC : 0 ≤ C)
    (as bs : List (SymbolProjectionPathFactor d)) :
    0 ≤ budgetedPathMarkedCommutator C as bs :=
  add_nonneg
    (mul_nonneg (projectionPathProductBudget_nonneg _)
      (add_nonneg (projectionPathCommutatorBudget_nonneg _)
        (mul_nonneg hC (projectionPathProductBudget_nonneg _))))
    (mul_nonneg (projectionPathCommutatorBudget_nonneg _)
      (projectionPathProductBudget_nonneg _))

theorem budgetedPathMarkedCommutator_eq (C : ℝ≥0)
    (as bs : List (SymbolProjectionPathFactor d)) (m : BoundedSymbol (Point d))
    (hm : m.bound = 1) :
    projectionPathCommutatorBudget
      (symbolProjectionPath as ++ .letter (symbolProjectionLetter m C) :: symbolProjectionPath bs) =
        budgetedPathMarkedCommutator C as bs := by
  rw [projectionPathCommutatorBudget_append]
  change _ * ((m.bound : ℝ) * _ + (C : ℝ) * _) + _ * ((m.bound : ℝ) * _) = _
  rw [hm]
  simp only [NNReal.coe_one, one_mul, budgetedPathMarkedCommutator]

end HighDimensionalNeumannPolya
