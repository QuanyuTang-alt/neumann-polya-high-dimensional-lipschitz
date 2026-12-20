module

public import HighDimensionalNeumannPolya.PrimaryAngularSequence
public import Mathlib.Algebra.BigOperators.Option

/-!
Embedding the literal rotation into any finite coordinate space.
Only the current coordinate and the fresh auxiliary coordinate change;
every other coordinate is fixed. This supplies actual smooth matrices
for composing the full primary splitting.
-/

@[expose] public noncomputable section

open scoped Matrix

namespace HighDimensionalNeumannPolya

variable {α : Type*} [Fintype α] [DecidableEq α]

def primaryCornerRotation (c s : ℝ) (a : α) : Matrix (Option α) (Option α) ℝ
  | none, none => c
  | none, some j => if j = a then s else 0
  | some i, none => if i = a then -s else 0
  | some i, some j => if i = a then (if j = a then c else 0)
      else (if i = j then 1 else 0)

omit [Fintype α] in
theorem primaryCornerRotation_transpose (c s : ℝ) (a : α) :
    (primaryCornerRotation c s a).transpose = primaryCornerRotation c (-s) a := by
  ext i j
  cases i with
  | none => cases j <;> simp [primaryCornerRotation]
  | some i =>
    cases j with
    | none => simp [primaryCornerRotation]
    | some j =>
      by_cases hi : i = a <;> by_cases hj : j = a <;>
        simp [primaryCornerRotation, hi, hj, eq_comm]

theorem primaryCornerRotation_mul (c s c' s' : ℝ) (a : α) :
    primaryCornerRotation c s a * primaryCornerRotation c' s' a =
      primaryCornerRotation (c * c' - s * s') (c * s' + s * c') a := by
  ext i j
  cases i with
  | none =>
    cases j with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, primaryCornerRotation]
      ring
    | some j =>
      by_cases hj : j = a <;>
        simp +contextual [Matrix.mul_apply, Fintype.sum_option, primaryCornerRotation, hj,
          mul_ite]
  | some i =>
    cases j with
    | none =>
      by_cases hi : i = a <;>
        simp +contextual [Matrix.mul_apply, Fintype.sum_option, primaryCornerRotation, hi,
          mul_ite]
    | some j =>
      by_cases hi : i = a <;> by_cases hj : j = a <;>
        subst_vars <;>
        simp_all +contextual [Matrix.mul_apply, Fintype.sum_option, primaryCornerRotation,
          mul_ite] <;> ring_nf
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro b _ hbj
        simp [hbj]
      · simp

omit [Fintype α] in
theorem primaryCornerRotation_one (a : α) : primaryCornerRotation 1 0 a = 1 := by
  ext i j
  cases i with
  | none => cases j <;> simp [primaryCornerRotation]
  | some i =>
    cases j with
    | none => simp [primaryCornerRotation]
    | some j =>
      by_cases hi : i = a <;> by_cases hj : j = a <;>
        subst_vars <;> simp_all [primaryCornerRotation, Matrix.one_apply, ne_comm]

def primaryAngularCorner (u : ℝ) (a : α) : Matrix (Option α) (Option α) ℝ :=
  primaryCornerRotation (Real.cos (primaryAngularAngle u))
    (Real.sin (primaryAngularAngle u)) a

theorem primaryAngularCorner_orthogonal (u : ℝ) (a : α) :
    primaryAngularCorner u a * (primaryAngularCorner u a).transpose = 1 := by
  unfold primaryAngularCorner
  rw [primaryCornerRotation_transpose, primaryCornerRotation_mul]
  have h₀ : Real.cos (primaryAngularAngle u) * Real.cos (primaryAngularAngle u) -
      Real.sin (primaryAngularAngle u) * -Real.sin (primaryAngularAngle u) = 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq (primaryAngularAngle u)]
  have h₁ : Real.cos (primaryAngularAngle u) * -Real.sin (primaryAngularAngle u) +
      Real.sin (primaryAngularAngle u) * Real.cos (primaryAngularAngle u) = 0 := by ring
  rw [h₀, h₁, primaryCornerRotation_one]

theorem primaryAngularCorner_orthogonal_reverse (u : ℝ) (a : α) :
    (primaryAngularCorner u a).transpose * primaryAngularCorner u a = 1 := by
  unfold primaryAngularCorner
  rw [primaryCornerRotation_transpose, primaryCornerRotation_mul]
  have h₀ : Real.cos (primaryAngularAngle u) * Real.cos (primaryAngularAngle u) -
      -Real.sin (primaryAngularAngle u) * Real.sin (primaryAngularAngle u) = 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq (primaryAngularAngle u)]
  have h₁ : Real.cos (primaryAngularAngle u) * Real.sin (primaryAngularAngle u) +
      -Real.sin (primaryAngularAngle u) * Real.cos (primaryAngularAngle u) = 0 := by ring
  rw [h₀, h₁, primaryCornerRotation_one]

omit [Fintype α] in
theorem primaryAngularCorner_entry_contDiff (a : α) (i j : Option α) {n : ℕ∞} :
    ContDiff ℝ n (fun u => primaryAngularCorner u a i j) := by
  cases i with
  | none =>
    cases j with
    | none => exact primaryAngularAngle_contDiff.cos
    | some j =>
      by_cases hj : j = a
      · simpa only [primaryAngularCorner, primaryCornerRotation, hj, ↓reduceIte] using
          (primaryAngularAngle_contDiff.sin (n := n))
      · simpa only [primaryAngularCorner, primaryCornerRotation, hj, ↓reduceIte] using
          (contDiff_const : ContDiff ℝ n (fun _ : ℝ => (0 : ℝ)))
  | some i =>
    cases j with
    | none =>
      by_cases hi : i = a
      · simpa only [primaryAngularCorner, primaryCornerRotation, hi, ↓reduceIte] using
          (primaryAngularAngle_contDiff.sin.neg (n := n))
      · simpa only [primaryAngularCorner, primaryCornerRotation, hi, ↓reduceIte] using
          (contDiff_const : ContDiff ℝ n (fun _ : ℝ => (0 : ℝ)))
    | some j =>
      by_cases hi : i = a
      · by_cases hj : j = a
        · simpa only [primaryAngularCorner, primaryCornerRotation, hi, hj, ↓reduceIte] using
            (primaryAngularAngle_contDiff.cos (n := n))
        · simpa only [primaryAngularCorner, primaryCornerRotation, hi, hj, ↓reduceIte] using
            (contDiff_const : ContDiff ℝ n (fun _ : ℝ => (0 : ℝ)))
      · change ContDiff ℝ n (fun _ : ℝ => if i = a then _ else _)
        simp only [hi, ↓reduceIte]
        exact contDiff_const

end HighDimensionalNeumannPolya
