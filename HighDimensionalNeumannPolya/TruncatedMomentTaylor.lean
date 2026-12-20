module

public import HighDimensionalNeumannPolya.TruncatedMoment

/-!
A scalar estimate for the compressed moment. The Taylor remainder costs
a fixed constant on the low spectral tail. Above √q it costs 1 + 16 q.
This allows the same small-tail lemma to control both error terms.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya
open FrozenTrial

def momentRemainderConstant : ℝ := 5 + 36 * transitionDerivativeBound

theorem momentRemainderConstant_pos : 0 < momentRemainderConstant := by
  have h := transitionDerivativeBound_pos
  unfold momentRemainderConstant
  positivity

theorem momentSlope_abs_sub_le (q x y : ℝ) :
    |momentSlope q x - momentSlope q y| ≤
      transitionDerivativeBound * (|x - y| / q ^ 2) := by
  have h := smoothTransition_lipschitz.dist_le_mul (x / q ^ 2 - 2) (y / q ^ 2 - 2)
  rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right, ← sub_div,
    abs_div, abs_of_nonneg (sq_nonneg q)] at h
  exact h

theorem momentSlope_sq_difference_bound {q a x : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (hx : 0 ≤ x) :
    (momentSlope q (x ^ 2) - momentSlope q (a ^ 2)) * (x ^ 2 - a ^ 2) ≤
      (3 + 36 * transitionDerivativeBound) * (x - a) ^ 2 := by
  have hD := transitionDerivativeBound_pos
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  by_cases h : x + a ≤ 6 * q
  · refine (mul_le_mul_of_nonneg_right (momentSlope_abs_sub_le q (x ^ 2) (a ^ 2))
      (abs_nonneg _)).trans ?_
    calc
      _ = transitionDerivativeBound * ((x + a) ^ 2 / q ^ 2) * (x - a) ^ 2 := by
        rw [show ∀ u v c : ℝ, c * (u / v) * u = c * (u ^ 2 / v) by intros; ring, sq_abs]
        ring
      _ ≤ transitionDerivativeBound * 36 * (x - a) ^ 2 := by
        have hratio : (x + a) ^ 2 / q ^ 2 ≤ 36 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith only [pow_le_pow_left₀ (add_nonneg hx ha) h 2]
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · by_cases hb : 2 * q ≤ x ∧ 2 * q ≤ a
    · have hall (y : ℝ) (hy : 2 * q ≤ y) : momentSlope q (y ^ 2) = 1 :=
        momentSlope_one hq (by
          nlinarith only [sq_nonneg q, pow_le_pow_left₀ (by positivity : 0 ≤ 2 * q) hy 2])
      rw [hall x hb.1, hall a hb.2, sub_self, abs_zero, zero_mul]
      positivity
    have hdiff : x + a ≤ 3 * |x - a| := by
      by_cases hx' : 2 * q ≤ x
      · have ha' : ¬ 2 * q ≤ a := fun hh => hb ⟨hx',hh⟩
        linarith only [h, ha', le_abs_self (x - a)]
      · linarith only [h, hx', neg_le_abs (x - a)]
    have hl : |momentSlope q (x ^ 2) - momentSlope q (a ^ 2)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [momentSlope_le q (x ^ 2), momentSlope_le q (a ^ 2),
        momentSlope_nonneg q (x ^ 2), momentSlope_nonneg q (a ^ 2)]
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx ha)]
    calc
      _ ≤ 1 * (3 * |x - a| * |x - a|) := by gcongr
      _ = 3 * (x - a) ^ 2 := by rw [one_mul, mul_assoc, ← sq, sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem truncatedMoment_quadratic_low {q a x : ℝ} (hq : 0 < q)
    (ha : 0 ≤ a) (hx : 0 ≤ x) :
    truncatedMoment q (x ^ 2) ≤
      truncatedMoment q (a ^ 2) + 2 * a * momentSlope q (a ^ 2) * (x - a) +
        (momentRemainderConstant - 1) * (x - a) ^ 2 := by
  have ht := truncatedMoment_tangent q (x ^ 2) (a ^ 2)
  have hs := momentSlope_sq_difference_bound hq ha hx
  have he := mul_le_of_le_one_left (sq_nonneg (x - a)) (momentSlope_le q (a ^ 2))
  unfold momentRemainderConstant
  linarith only [ht, hs, he]

theorem truncatedMoment_quadratic_high {q a x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 16)
    (ha : Real.sqrt q < a) :
    truncatedMoment q (x ^ 2) ≤
      truncatedMoment q (a ^ 2) + 2 * a * (x - a) + (1 + 16 * q) * (x - a) ^ 2 := by
  have ha₀ : 0 ≤ a := (Real.sqrt_nonneg _).trans ha.le
  have ha₂ : q < a ^ 2 := (Real.sqrt_lt hq.le ha₀).mp ha
  by_cases h : 3 * q ^ 2 ≤ x ^ 2
  · have ht := truncatedMoment_tangent q (x ^ 2) (a ^ 2)
    rw [momentSlope_one hq h] at ht
    linarith only [ht, mul_nonneg hq.le (sq_nonneg (x - a))]
  have h₁ : 4 * q ≤ a := by
    by_contra! hlt
    nlinarith only [ha₂, pow_le_pow_left₀ ha₀ hlt.le 2, mul_le_mul_of_nonneg_right hq' hq.le]
  have h₂ : x ≤ 2 * q := by
    by_contra! hlt
    nlinarith only [h, sq_nonneg q, pow_le_pow_left₀ (by positivity) hlt.le 2]
  have h₃ : q ≤ 4 * (x - a) ^ 2 := by
    nlinarith only [ha₂, pow_le_pow_left₀ ha₀ (show a ≤ 2 * (a - x) by linarith only [h₁,h₂]) 2]
  linarith only [truncatedMoment_lower hq (a ^ 2),
    truncatedMoment_le (q := q) (sq_nonneg x), mul_le_mul_of_nonneg_left h₃ hq.le,
    sq_nonneg q]

def momentVarianceCoefficient (q a : ℝ) : ℝ :=
  2 * momentSlope q (a ^ 2) - (1 - 16 * q) +
    if a ≤ Real.sqrt q then momentRemainderConstant else 0

theorem truncatedMoment_quadratic {q a x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 16)
    (ha : 0 ≤ a) (hx : 0 ≤ x) :
    truncatedMoment q (x ^ 2) ≤
      truncatedMoment q (a ^ 2) + 2 * a * momentSlope q (a ^ 2) * (x - a) +
        momentVarianceCoefficient q a * (x - a) ^ 2 := by
  unfold momentVarianceCoefficient
  split
  · refine (truncatedMoment_quadratic_low hq ha hx).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by linarith [momentSlope_nonneg q (a ^ 2)]) (sq_nonneg _))
  · next h =>
    have h₁ : 3 * q ^ 2 ≤ a ^ 2 := by
      nlinarith only [(Real.sqrt_lt hq.le ha).mp (lt_of_not_ge h),
        mul_le_mul_of_nonneg_right hq' hq.le, sq_nonneg q]
    rw [momentSlope_one hq h₁, mul_one, add_zero,
      show (2 : ℝ) * 1 - (1 - 16 * q) = 1 + 16 * q by ring]
    exact truncatedMoment_quadratic_high hq hq' (lt_of_not_ge h)

end HighDimensionalNeumannPolya
