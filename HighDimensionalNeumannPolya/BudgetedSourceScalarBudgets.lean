module

public import HighDimensionalNeumannPolya.BudgetedSourceTwoDampedTrace

/-!
Every generic source-word constant is a function of scalar value budgets,
commutator budgets and the original kernel pattern. It is independent of
the coefficient symbols, frames, translations, domains and dimensions.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

structure SourceCoefficientBudget where
  bound : ℝ≥0
  commutatorBound : ℝ≥0
  kind : RadialKernelKind

variable {d : ℕ}

def BudgetedSourceLetter.budget (a : BudgetedSourceLetter d) : SourceCoefficientBudget :=
  ⟨a.weight.bound, a.weight.commutatorBound, a.kind⟩

def sourceCoefficientProductBudget : List SourceCoefficientBudget → ℝ
  | [] => 1
  | a :: as => a.bound * sourceCoefficientProductBudget as

def sourceCoefficientSmallPrefixBudget (b D : ℝ) : List SourceCoefficientBudget → ℝ
  | [] => 0
  | a :: as => D * a.commutatorBound * sourceCoefficientProductBudget as +
      sourceCoefficientSmallPrefixBudget (b * a.bound)
        (b * a.commutatorBound + D * a.bound) as

def sourceCoefficientPositionPathProductBudget (C : CompactRadialProfile) :
    List SourceCoefficientBudget → ℝ
  | [] => 1
  | a :: as => a.bound * C.bound * sourceCoefficientPositionPathProductBudget C as

def sourceCoefficientPositionPathCommutatorBudget (C : CompactRadialProfile) (T : ℝ) :
    List SourceCoefficientBudget → ℝ
  | [] => 0
  | a :: as => a.bound * C.bound * sourceCoefficientPositionPathCommutatorBudget C T as +
      (a.bound * C.commutatorBound T + a.commutatorBound * C.bound) *
        sourceCoefficientPositionPathProductBudget C as

def sourceCoefficientCompactWordBudget (τ : ℝ≥0) (C : CompactRadialProfile)
    (as : List SourceCoefficientBudget) : ℝ :=
  (as.map (fun a => (a.bound : ℝ) * a.kind.normBudget τ * C.bound)).prod

theorem sourceCoefficient_letters_productBudget (as : List (BudgetedSourceLetter d)) :
    projectionProductBudget (as.map (fun a => a.weight.letter)) =
      sourceCoefficientProductBudget (as.map BudgetedSourceLetter.budget) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, projectionProductBudget, sourceCoefficientProductBudget, ih]
    rfl

theorem sourceCoefficient_smallPrefixBudget (b D : ℝ) (as : List (BudgetedSourceLetter d)) :
    smallPrefixTraceBudget b D (as.map (fun a => a.weight.letter)) =
      sourceCoefficientSmallPrefixBudget b D (as.map BudgetedSourceLetter.budget) := by
  induction as generalizing b D with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, smallPrefixTraceBudget, sourceCoefficientSmallPrefixBudget,
      sourceCoefficient_letters_productBudget, ih]
    rfl

theorem sourceCoefficient_positionPath_budgets (C : CompactRadialProfile) (v T : ℝ)
    (as : List (BudgetedSourceLetter d)) :
    projectionPathProductBudget (symbolProjectionPath (budgetedSourcePositionPath C v T as)) =
      sourceCoefficientPositionPathProductBudget C (as.map BudgetedSourceLetter.budget) ∧
    projectionPathCommutatorBudget (symbolProjectionPath (budgetedSourcePositionPath C v T as)) =
      sourceCoefficientPositionPathCommutatorBudget C T (as.map BudgetedSourceLetter.budget) := by
  induction as with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    change projectionPathProductBudget
      (symbolProjectionPath (a.positionPath C v T ++ budgetedSourcePositionPath C v T as)) = _ ∧
      projectionPathCommutatorBudget
        (symbolProjectionPath (a.positionPath C v T ++ budgetedSourcePositionPath C v T as)) = _
    rw [symbolProjectionPath_append, projectionPathProductBudget_append,
      projectionPathCommutatorBudget_append, ih.1, ih.2]
    simp only [BudgetedSourceLetter.positionPath, symbolProjectionPath,
      projectionPathProductBudget, projectionPathCommutatorBudget, BudgetedSymbol.letter,
      CompactRadialProfile.budgetedSymbol, mul_one, mul_zero, List.map_cons,
      sourceCoefficientPositionPathProductBudget, sourceCoefficientPositionPathCommutatorBudget,
      BudgetedSourceLetter.budget]
    constructor
    · trivial
    · ring

theorem sourceCoefficient_compactWord_budget (τ : ℝ≥0) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) :
    budgetedSourceCompactWordBudget τ C as =
      sourceCoefficientCompactWordBudget τ C (as.map BudgetedSourceLetter.budget) := by
  simp only [budgetedSourceCompactWordBudget, sourceCoefficientCompactWordBudget,
    List.map_map, Function.comp_def, BudgetedSourceLetter.budget]

def sourceCoefficientSmallProjectionBudget (D : ℝ) (a : SourceCoefficientBudget)
    (as : List SourceCoefficientBudget) : ℝ :=
  sourceCoefficientSmallPrefixBudget a.bound
    (a.commutatorBound + D * a.bound) as

theorem sourceCoefficient_smallProjection_budget (D : ℝ)
    (a : BudgetedSourceLetter d) (as : List (BudgetedSourceLetter d)) :
    budgetedSourceSmallProjectionConstant D a as =
      sourceCoefficientSmallProjectionBudget D a.budget (as.map BudgetedSourceLetter.budget) :=
  sourceCoefficient_smallPrefixBudget _ _ as

def sourceCoefficientSmallSingleBudget (C : CompactRadialProfile) (T D : ℝ)
    (q : SourceCoefficientBudget) (before after : List SourceCoefficientBudget) : ℝ :=
  let pA := sourceCoefficientPositionPathProductBudget C after
  let cA := sourceCoefficientPositionPathCommutatorBudget C T after
  let pB := sourceCoefficientPositionPathProductBudget C before
  let cB := sourceCoefficientPositionPathCommutatorBudget C T before
  Real.sqrt (radialDampedSquareConstant T C C) *
    (pA * (pB * q.commutatorBound + cB * q.bound + D * (pB * q.bound)) +
      cA * (pB * q.bound)) +
    pA * (pB * q.bound) * radialDampedSingleConstant T C C

theorem sourceCoefficient_smallSingle_budget (C : CompactRadialProfile) (v T D : ℝ)
    (q : BudgetedSourceLetter d) (before after : List (BudgetedSourceLetter d)) :
    budgetedSmallSingleDampedConstant T D (budgetedSourcePositionPath C v T after)
      (budgetedSourcePositionPath C v T before ++ [.multiplier q.weight]) C C =
      sourceCoefficientSmallSingleBudget C T D q.budget
        (before.map BudgetedSourceLetter.budget) (after.map BudgetedSourceLetter.budget) := by
  unfold budgetedSmallSingleDampedConstant budgetedPathMarkedCommutator
  rw [symbolProjectionPath_append, projectionPathCommutatorBudget_append,
    projectionPathProductBudget_append,
    (sourceCoefficient_positionPath_budgets C v T before).1,
    (sourceCoefficient_positionPath_budgets C v T before).2,
    (sourceCoefficient_positionPath_budgets C v T after).1,
    (sourceCoefficient_positionPath_budgets C v T after).2]
  simp only [symbolProjectionPath, projectionPathProductBudget, projectionPathCommutatorBudget,
    BudgetedSymbol.letter, mul_one, mul_zero, zero_add, sourceCoefficientSmallSingleBudget,
    BudgetedSourceLetter.budget]

def sourceCoefficientSmallTwoBudget (τ : ℝ≥0) (T : ℝ) (C : CompactRadialProfile)
    (q s : SourceCoefficientBudget) (before between after : List SourceCoefficientBudget) : ℝ :=
  sourceCoefficientCompactWordBudget τ C before * sourceCoefficientCompactWordBudget τ C between *
    sourceCoefficientCompactWordBudget τ C after * q.bound * s.bound *
      Real.sqrt (radialDampedSquareConstant T C C) * Real.sqrt (radialDampedSquareConstant T C C)

theorem sourceCoefficient_smallTwo_budget (τ : ℝ≥0) (T : ℝ) (C : CompactRadialProfile)
    (q s : BudgetedSourceLetter d) (before between after : List (BudgetedSourceLetter d)) :
    budgetedSourceTwoDampedConstant τ T C q s before between after =
      sourceCoefficientSmallTwoBudget τ T C q.budget s.budget
        (before.map BudgetedSourceLetter.budget) (between.map BudgetedSourceLetter.budget)
        (after.map BudgetedSourceLetter.budget) := by
  unfold budgetedSourceTwoDampedConstant
  rw [sourceCoefficient_compactWord_budget, sourceCoefficient_compactWord_budget,
    sourceCoefficient_compactWord_budget]
  rfl

end HighDimensionalNeumannPolya
