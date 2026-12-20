module

public import HighDimensionalNeumannPolya.FrozenCutoff

/-!
The two bounds at the sharp square-root edge, and actual uniform
approximation by the manuscript's positive-scale regularization.
-/

@[expose] public noncomputable section

open Set

namespace HighDimensionalNeumannPolya

theorem sqrtEdgeDifference_le {x y : ℝ} (hx : 0 < x) (hy : y ≤ x) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ min x ((x - y) ^ 2 / x) := by
  have hsx := Real.sq_sqrt hx.le
  have hsy0 := Real.sqrt_nonneg y
  have hsx0 := Real.sqrt_nonneg x
  have horder := Real.sqrt_le_sqrt hy
  apply le_min
  · nlinarith only [hsx, hsy0, hsx0, horder]
  · apply (le_div_iff₀ hx).mpr
    by_cases hy0 : 0 ≤ y
    · have hsy := Real.sq_sqrt hy0
      have hsum : x ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
        nlinarith only [hsx, hsx0, hsy0]
      have hid : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
        nlinarith only [hsx, hsy]
      have hid' := congrArg (fun z : ℝ => z ^ 2) hid
      rw [mul_pow] at hid'
      exact (mul_le_mul_of_nonneg_left hsum
        (sq_nonneg (Real.sqrt x - Real.sqrt y))).trans_eq hid'
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hy0), sub_zero, hsx]
      nlinarith only [hx, le_of_not_ge hy0, sq_nonneg y]

namespace FrozenTrial

theorem abs_cutoffRoot_sub_sqrt_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |cutoffRoot a x - Real.sqrt x| ≤ Real.sqrt a := by
  by_cases hx : a ≤ x
  · rw [cutoffRoot_eq_sqrt ha hx, sub_self, abs_zero]
    exact Real.sqrt_nonneg a
  · rw [abs_of_nonpos (sub_nonpos.mpr (cutoffRoot_le_sqrt a x))]
    have hsq := Real.sqrt_le_sqrt (le_of_not_ge hx)
    linarith only [hsq, cutoffRoot_nonneg a x]

theorem cutoffH_le_positive (a x : ℝ) : cutoffH a x ≤ max x 0 := by
  have h := cutoffRoot_le_sqrt a x
  have hs := Real.sq_sqrt (le_max_right x 0)
  have hid : Real.sqrt x = Real.sqrt (max x 0) := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx]
    · rw [max_eq_right (le_of_not_ge hx),
        Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx), Real.sqrt_zero]
  rw [hid] at h
  unfold cutoffH
  nlinarith only [h, hs, cutoffRoot_nonneg a x, Real.sqrt_nonneg (max x 0)]

theorem abs_cutoffH_sub_positive_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |cutoffH a x - max x 0| ≤ a := by
  by_cases hx : a ≤ x
  · rw [cutoffH, cutoffRoot_sq ha hx, max_eq_left (ha.le.trans hx), sub_self, abs_zero]
    exact ha.le
  · rw [abs_of_nonpos (sub_nonpos.mpr (cutoffH_le_positive a x))]
    have hmax : max x 0 ≤ a := max_le (le_of_not_ge hx) ha.le
    have hnon : 0 ≤ cutoffH a x := sq_nonneg _
    linarith only [hmax, hnon]

theorem abs_cutoffM_sub_positive_sq_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |cutoffM a x - max x 0 ^ 2| ≤ a ^ 2 := by
  by_cases hx : 0 ≤ x
  · have hsq : cutoffM a x - x ^ 2 = -(cutoffH a x - x) ^ 2 := by
      unfold cutoffM
      ring
    have h := abs_cutoffH_sub_positive_le ha x
    rw [max_eq_left hx] at h ⊢
    rw [hsq, abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hab := abs_nonneg (cutoffH a x - x)
    nlinarith only [h, hab, sq_abs (cutoffH a x - x), ha]
  · have hroot : cutoffRoot a x = 0 :=
      cutoffRoot_zero ha ((le_of_not_ge hx).trans (by positivity))
    simp only [cutoffM, cutoffH, hroot, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero, max_eq_right (le_of_not_ge hx), abs_zero]
    exact sq_nonneg a

end FrozenTrial

end HighDimensionalNeumannPolya
