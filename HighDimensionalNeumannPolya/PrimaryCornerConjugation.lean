module

public import HighDimensionalNeumannPolya.PrimaryMatrixPadding

/-!
The embedded rotation conjugates the literal current and auxiliary
entries, fixing every other diagonal entry. No permutation is chosen.
-/

@[expose] public noncomputable section

open scoped Matrix

namespace HighDimensionalNeumannPolya

variable {α : Type*} [Fintype α] [DecidableEq α]

def primaryCornerInput (u v : ℝ) (a : α) (f : α → ℝ) : Option α → ℝ :=
  Option.elim' v (fun i => if i = a then v * primaryAngularRise u * primaryAngularFall u
    else f i)

def primaryCornerOutput (u v : ℝ) (a : α) (f : α → ℝ) : Option α → ℝ :=
  Option.elim' (v * primaryAngularRise u)
    (fun i => if i = a then v * primaryAngularFall u else f i)

theorem primaryAngularCorner_conjugates (u v : ℝ) (a : α) (f : α → ℝ) :
    primaryAngularCorner u a * Matrix.diagonal (primaryCornerInput u v a f) *
        (primaryAngularCorner u a).transpose =
      Matrix.diagonal (primaryCornerOutput u v a f) := by
  obtain ⟨h₀, h₁, h₂⟩ := primaryAngular_rotation_diagonal u
  ext i j
  cases i with
  | none =>
    cases j with
    | none =>
      simp +contextual [Matrix.mul_apply, Matrix.diagonal_apply, Fintype.sum_option,
        primaryAngularCorner, primaryCornerRotation, primaryCornerInput, primaryCornerOutput,
        mul_ite]
      linear_combination v * h₀
    | some j =>
      by_cases hj : j = a
      · subst j
        simp +contextual [Matrix.mul_apply, Matrix.diagonal_apply, Fintype.sum_option,
          primaryAngularCorner, primaryCornerRotation, primaryCornerInput, primaryCornerOutput,
          mul_ite]
        linear_combination -v * h₂
      · simp +contextual [Matrix.mul_apply, Matrix.diagonal_apply, Fintype.sum_option,
          primaryAngularCorner, primaryCornerRotation, primaryCornerInput, primaryCornerOutput,
          hj, mul_ite]
  | some i =>
    cases j with
    | none =>
      by_cases hi : i = a
      · subst i
        simp +contextual [Matrix.mul_apply, Matrix.diagonal_apply, Fintype.sum_option,
          primaryAngularCorner, primaryCornerRotation, primaryCornerInput, primaryCornerOutput,
          mul_ite]
        linear_combination -v * h₂
      · simp +contextual [Matrix.mul_apply, Matrix.diagonal_apply, Fintype.sum_option,
          primaryAngularCorner, primaryCornerRotation, primaryCornerInput, primaryCornerOutput,
          hi, mul_ite, ite_mul]
    | some j =>
      by_cases hi : i = a <;> by_cases hj : j = a <;> subst_vars <;>
        simp_all +contextual [Matrix.mul_apply, Matrix.diagonal_apply, Fintype.sum_option,
          primaryAngularCorner, primaryCornerRotation, primaryCornerInput, primaryCornerOutput,
          mul_ite, ite_mul, ne_comm]
      · linear_combination v * h₁
      · simp [Ne.symm hj]
      · simp [Ne.symm hi, Ne.symm hj]

end HighDimensionalNeumannPolya
