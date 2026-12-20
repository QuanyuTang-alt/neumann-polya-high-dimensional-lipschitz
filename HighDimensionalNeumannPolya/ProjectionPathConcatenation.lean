module

public import HighDimensionalNeumannPolya.ProjectionWordConcatenation
public import HighDimensionalNeumannPolya.ProjectionPathBudgetAppend

/-! Concatenation with a marked vertex in an arbitrary projection path. -/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem projectionPathHasProjection_append (us vs : List (ProjectionPathFactor H)) :
    projectionPathHasProjection (us ++ vs) =
      (projectionPathHasProjection us || projectionPathHasProjection vs) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | letter u => exact ih
    | projection => rfl

end HighDimensionalNeumannPolya
