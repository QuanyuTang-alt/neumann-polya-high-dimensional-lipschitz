module

public import HighDimensionalNeumannPolya.SourceResolventTraceError

/-!
Polynomial parameter bounds for the linear and quadratic resolvent
trace errors. The constants do not depend on the boundary parameters.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

def uniformSignedResolventErrorConstant (Q K Λ₀ : ℝ) : ℝ :=
  Q + 2 * Λ₀⁻¹ * K * Q ^ 2

theorem uniformSignedResolventErrorConstant_nonneg {Q K Λ₀ : ℝ}
    (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hΛ₀ : 0 < Λ₀) :
    0 ≤ uniformSignedResolventErrorConstant Q K Λ₀ := by
  unfold uniformSignedResolventErrorConstant
  positivity

theorem uniform_signed_resolvent_error_algebra {Q K z z₀ A y w : ℝ}
    (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hz : 0 ≤ z) (hzz : z ≤ z₀)
    (hA : 1 ≤ A) (hy : 1 ≤ y) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    let B := Q * A ^ 10 * y ^ 10 * w
    z * B + 2 * z ^ 2 * (K * y) * B ^ 2 ≤
      z * (Q + 2 * z₀ * K * Q ^ 2) * A ^ 20 * y ^ 21 * w := by
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hy0 : 0 ≤ y := le_trans zero_le_one hy
  have hA10 : A ^ 10 ≤ A ^ 20 := pow_le_pow_right₀ hA (by norm_num)
  have hy10 : y ^ 10 ≤ y ^ 21 := pow_le_pow_right₀ hy (by norm_num)
  have hw2 : w ^ 2 ≤ w := by nlinarith only [mul_le_mul_of_nonneg_left hw1 hw]
  have hlin : Q * A ^ 10 * y ^ 10 * w ≤ Q * A ^ 20 * y ^ 21 * w :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hA10 hQ) hy10
        (pow_nonneg hy0 _) (mul_nonneg hQ (pow_nonneg hA0 _))) hw
  have hquad : z * w ^ 2 ≤ z₀ * w :=
    mul_le_mul hzz hw2 (sq_nonneg w) (hz.trans hzz)
  dsimp only
  calc
    _ ≤ z * (Q * A ^ 20 * y ^ 21 * w) +
        (2 * z * K * Q ^ 2 * A ^ 20 * y ^ 21) * (z₀ * w) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hlin hz)
      calc
        _ = (2 * z * K * Q ^ 2 * A ^ 20 * y ^ 21) * (z * w ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hquad (by positivity)
    _ = _ := by ring

theorem inverse_boundary_parameter_ge_one {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ u⁻¹ := by
  exact (one_le_inv₀ hu).mpr hu1

theorem sourceColumnWord_exp_le_one (ε : ℝ≥0) (n : ℕ) :
    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sourceColumnWordRate_pos ε).le)
    (Nat.cast_nonneg _)

end HighDimensionalNeumannPolya
