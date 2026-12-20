module

public import HighDimensionalNeumannPolya.SmallSymbolNormalization

/-! Exact concatenation of original projection words and their scalar budgets. -/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem projectionFreeProduct_append (us vs : List (ProjectionLetter H)) :
    projectionFreeProduct (us ++ vs) = projectionFreeProduct us * projectionFreeProduct vs := by
  induction us with
  | nil => exact (one_mul _).symm
  | cons u us ih =>
    simp only [List.cons_append, projectionFreeProduct, ih, mul_assoc]

theorem projectionWord_append (P : H →L[ℂ] H) (hP : P * P = P)
    (us vs : List (ProjectionLetter H)) :
    projectionWord P (us ++ vs) = projectionWord P us * projectionWord P vs := by
  induction us with
  | nil => exact (projectionWord_left P hP vs).symm
  | cons u us ih =>
    simp only [List.cons_append, projectionWord, ih, mul_assoc]

theorem projectionProductBudget_append (us vs : List (ProjectionLetter H)) :
    projectionProductBudget (us ++ vs) =
      projectionProductBudget us * projectionProductBudget vs := by
  induction us with
  | nil => exact (one_mul _).symm
  | cons u us ih =>
    simp only [List.cons_append, projectionProductBudget, ih, mul_assoc]

theorem projectionCommutatorBudget_append (us vs : List (ProjectionLetter H)) :
    projectionCommutatorBudget (us ++ vs) =
      projectionCommutatorBudget us * projectionProductBudget vs +
        projectionProductBudget us * projectionCommutatorBudget vs := by
  induction us with
  | nil => simp only [List.nil_append, projectionCommutatorBudget,
      projectionProductBudget, zero_mul, one_mul, zero_add]
  | cons u us ih =>
    simp only [List.cons_append, projectionCommutatorBudget, projectionProductBudget,
      projectionProductBudget_append, ih]
    ring

def markedProjectionCommutatorBudget (C : ℝ) (us vs : List (ProjectionLetter H)) : ℝ :=
  projectionCommutatorBudget us * projectionProductBudget vs +
    projectionProductBudget us * (projectionCommutatorBudget vs + C * projectionProductBudget vs)

theorem markedProjectionCommutatorBudget_nonneg {C : ℝ} (hC : 0 ≤ C)
    (us vs : List (ProjectionLetter H)) : 0 ≤ markedProjectionCommutatorBudget C us vs :=
  add_nonneg (mul_nonneg (projectionCommutatorBudget_nonneg us) (projectionProductBudget_nonneg vs))
    (mul_nonneg (projectionProductBudget_nonneg us)
      (add_nonneg (projectionCommutatorBudget_nonneg vs)
        (mul_nonneg hC (projectionProductBudget_nonneg vs))))

theorem markedProjectionCommutatorBudget_eq (u : ProjectionLetter H)
    (hb : u.bound = 1) (us vs : List (ProjectionLetter H)) :
    projectionCommutatorBudget (us ++ u :: vs) =
      markedProjectionCommutatorBudget u.commutatorBound us vs := by
  rw [projectionCommutatorBudget_append]
  simp only [projectionProductBudget, projectionCommutatorBudget, hb,
    NNReal.coe_one, one_mul, markedProjectionCommutatorBudget]

end HighDimensionalNeumannPolya
