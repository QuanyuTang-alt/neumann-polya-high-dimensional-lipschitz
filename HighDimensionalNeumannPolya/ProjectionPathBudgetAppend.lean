module

public import HighDimensionalNeumannPolya.ProjectionPathWords

/-!
Exact concatenation identities for literal projection paths. Their
budgets are multilinear in every letter's value and commutator bounds.
-/

@[expose] public noncomputable section

open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem projectionPathWord_append (P : H →L[ℂ] H)
    (us vs : List (ProjectionPathFactor H)) :
    projectionPathWord P (us ++ vs) = projectionPathWord P us * projectionPathWord P vs := by
  induction us with
  | nil => exact (one_mul _).symm
  | cons u us ih =>
    cases u <;> simp only [List.cons_append, projectionPathWord, ih, mul_assoc]

theorem projectionPathFreeProduct_append (us vs : List (ProjectionPathFactor H)) :
    projectionPathFreeProduct (us ++ vs) =
      projectionPathFreeProduct us * projectionPathFreeProduct vs := by
  induction us with
  | nil => exact (one_mul _).symm
  | cons u us ih =>
    cases u <;> simp only [List.cons_append, projectionPathFreeProduct, ih, mul_assoc]

theorem projectionPathProductBudget_append (us vs : List (ProjectionPathFactor H)) :
    projectionPathProductBudget (us ++ vs) =
      projectionPathProductBudget us * projectionPathProductBudget vs := by
  induction us with
  | nil => exact (one_mul _).symm
  | cons u us ih =>
    cases u <;> simp only [List.cons_append, projectionPathProductBudget, ih, mul_assoc]

theorem projectionPathCommutatorBudget_append (us vs : List (ProjectionPathFactor H)) :
    projectionPathCommutatorBudget (us ++ vs) =
      projectionPathProductBudget us * projectionPathCommutatorBudget vs +
        projectionPathCommutatorBudget us * projectionPathProductBudget vs := by
  induction us with
  | nil => simp only [List.nil_append, projectionPathProductBudget,
      projectionPathCommutatorBudget, one_mul, zero_mul, add_zero]
  | cons u us ih =>
    cases u with
    | letter u =>
      simp only [List.cons_append, projectionPathCommutatorBudget, projectionPathProductBudget,
        projectionPathProductBudget_append, ih]
      ring
    | projection => exact ih

theorem projectionPathProductBudget_distinguished (us vs : List (ProjectionPathFactor H))
    (u : ProjectionLetter H) (η b : ℝ≥0) (hb : u.bound = η * b) :
    projectionPathProductBudget (us ++ .letter u :: vs) =
      η * (projectionPathProductBudget us * b * projectionPathProductBudget vs) := by
  rw [projectionPathProductBudget_append]
  change _ * ((u.bound : ℝ) * _) = _
  rw [hb, NNReal.coe_mul]
  ring

theorem projectionPathCommutatorBudget_distinguished (us vs : List (ProjectionPathFactor H))
    (u : ProjectionLetter H) (η b K : ℝ≥0)
    (hb : u.bound = η * b) (hK : u.commutatorBound = η * K) :
    projectionPathCommutatorBudget (us ++ .letter u :: vs) =
      η * (projectionPathProductBudget us *
        (b * projectionPathCommutatorBudget vs + K * projectionPathProductBudget vs) +
          projectionPathCommutatorBudget us * b * projectionPathProductBudget vs) := by
  rw [projectionPathCommutatorBudget_append]
  change _ * ((u.bound : ℝ) * _ + (u.commutatorBound : ℝ) * _) +
    _ * ((u.bound : ℝ) * _) = _
  rw [hb, hK, NNReal.coe_mul, NNReal.coe_mul]
  ring

end HighDimensionalNeumannPolya
