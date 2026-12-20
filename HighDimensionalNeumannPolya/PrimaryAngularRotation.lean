module

public import HighDimensionalNeumannPolya.PrimaryAngularSupport
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul

/-!
The literal two-coordinate orthogonal rotation in the primary splitting.
Its conjugation sends the original and auxiliary diagonal entries to
the high and low outputs, with no spectral or commutator hypotheses.
-/

@[expose] public noncomputable section

open scoped Matrix

namespace HighDimensionalNeumannPolya

def primaryAngularRotation (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (primaryAngularAngle u), Real.sin (primaryAngularAngle u);
    -Real.sin (primaryAngularAngle u), Real.cos (primaryAngularAngle u)]

theorem primaryAngularRotation_orthogonal (u : ℝ) :
    primaryAngularRotation u * (primaryAngularRotation u).transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [primaryAngularRotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith only [Real.sin_sq_add_cos_sq (primaryAngularAngle u)]

theorem primaryAngularRotation_orthogonal_reverse (u : ℝ) :
    (primaryAngularRotation u).transpose * primaryAngularRotation u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [primaryAngularRotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith only [Real.sin_sq_add_cos_sq (primaryAngularAngle u)]

theorem primaryAngularRotation_entry_contDiff (i j : Fin 2) {n : ℕ∞} :
    ContDiff ℝ n (fun u => primaryAngularRotation u i j) := by
  fin_cases i <;> fin_cases j
  · exact primaryAngularAngle_contDiff.cos
  · exact primaryAngularAngle_contDiff.sin
  · exact primaryAngularAngle_contDiff.sin.neg
  · exact primaryAngularAngle_contDiff.cos

theorem primaryAngularRotation_conjugates (u v : ℝ) :
    primaryAngularRotation u *
        Matrix.diagonal ![v, v * primaryAngularRise u * primaryAngularFall u] *
          (primaryAngularRotation u).transpose =
      Matrix.diagonal ![v * primaryAngularRise u, v * primaryAngularFall u] := by
  obtain ⟨h₀, h₁, h₂⟩ := primaryAngular_rotation_diagonal u
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [primaryAngularRotation, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
  · linear_combination v * h₀
  · linear_combination -v * h₂
  · linear_combination -v * h₂
  · linear_combination v * h₁

end HighDimensionalNeumannPolya
