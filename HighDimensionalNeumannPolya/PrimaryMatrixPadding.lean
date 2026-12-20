module

public import HighDimensionalNeumannPolya.PrimaryCornerRotation

/-! Exact block padding of the finite primary multiplier matrices. -/

@[expose] public noncomputable section

open scoped Matrix

namespace HighDimensionalNeumannPolya

variable {α : Type*} [Fintype α] [DecidableEq α]

def primaryMatrixPad (v : ℝ) (M : Matrix α α ℝ) : Matrix (Option α) (Option α) ℝ
  | none, none => v
  | none, some _ => 0
  | some _, none => 0
  | some i, some j => M i j

omit [Fintype α] [DecidableEq α] in
theorem primaryMatrixPad_transpose (v : ℝ) (M : Matrix α α ℝ) :
    (primaryMatrixPad v M).transpose = primaryMatrixPad v M.transpose := by
  ext i j
  cases i <;> cases j <;> rfl

omit [DecidableEq α] in
theorem primaryMatrixPad_mul (v w : ℝ) (M N : Matrix α α ℝ) :
    primaryMatrixPad v M * primaryMatrixPad w N = primaryMatrixPad (v * w) (M * N) := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_option, primaryMatrixPad]

omit [Fintype α] in
theorem primaryMatrixPad_one : primaryMatrixPad 1 (1 : Matrix α α ℝ) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [primaryMatrixPad, Matrix.one_apply]

omit [Fintype α] in
theorem primaryMatrixPad_diagonal (v : ℝ) (f : α → ℝ) :
    primaryMatrixPad v (Matrix.diagonal f) =
      Matrix.diagonal (Option.elim' v f) := by
  ext i j
  cases i <;> cases j <;> simp [primaryMatrixPad, Matrix.diagonal_apply]

theorem primaryMatrixPad_conjugates (M : Matrix α α ℝ) (f g : α → ℝ)
    (h : M * Matrix.diagonal f * M.transpose = Matrix.diagonal g) (v : ℝ) :
    primaryMatrixPad 1 M * Matrix.diagonal (Option.elim' v f) *
        (primaryMatrixPad 1 M).transpose =
      Matrix.diagonal (Option.elim' v g) := by
  rw [primaryMatrixPad_transpose, ← primaryMatrixPad_diagonal, primaryMatrixPad_mul,
    primaryMatrixPad_mul, h, one_mul, mul_one, primaryMatrixPad_diagonal]

omit [Fintype α] [DecidableEq α] in
theorem primaryMatrixPad_entry_contDiff {β : Type*} [NormedAddCommGroup β]
    [NormedSpace ℝ β] {n : ℕ∞} {M : β → Matrix α α ℝ}
    (hM : ∀ i j, ContDiff ℝ n (fun y => M y i j)) (v : ℝ) (i j : Option α) :
    ContDiff ℝ n (fun y => primaryMatrixPad v (M y) i j) := by
  cases i <;> cases j
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact hM _ _

end HighDimensionalNeumannPolya
