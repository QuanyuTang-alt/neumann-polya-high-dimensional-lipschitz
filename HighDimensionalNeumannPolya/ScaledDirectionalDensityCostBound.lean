module

public import HighDimensionalNeumannPolya.AffineDirectionalDensityCost
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
The actual directional density cost at a small cell scale. A height
proportional to the scale and coercivity at least proportional to that
scale give the required inverse scale power `2q`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace HighDimensionalNeumannPolya

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P]

omit [BorelSpace P] in
theorem parameterDirectionalDensityCost_le_of_scaled_derivatives
    (μ : Measure P) (ρ : P → ℂ) (v : P) {κ h b D : ℝ}
    (hκ : 0 ≤ κ) (hh : 0 < h) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hD : 0 ≤ D)
    (hder : ∀ a < 4, parameterDirectionalDensityDerivativeL1 μ ρ v a ≤ D * h⁻¹ ^ a)
    (q : ℕ) :
    parameterDirectionalDensityCost μ ρ v κ (b * h) q ≤
      4 * D * (κ * (b * h))⁻¹ ^ q := by
  have hs : (∑ a ∈ Finset.range 4,
      (b * h) ^ a * parameterDirectionalDensityDerivativeL1 μ ρ v a) ≤ 4 * D := by
    calc
      _ ≤ ∑ _a ∈ Finset.range 4, D := by
        apply Finset.sum_le_sum
        intro a ha
        have he : (b * h) ^ a * (D * h⁻¹ ^ a) = D * b ^ a := by
          rw [mul_pow]
          calc
            _ = D * b ^ a * (h ^ a * h⁻¹ ^ a) := by ring
            _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hh.ne', one_pow, mul_one]
        exact ((mul_le_mul_of_nonneg_left (hder a (Finset.mem_range.mp ha))
          (pow_nonneg (mul_nonneg hb hh.le) a)).trans_eq he).trans
            ((mul_le_mul_of_nonneg_left (pow_le_one₀ hb hb1) hD).trans_eq (mul_one D))
      _ = _ := by simp
  unfold parameterDirectionalDensityCost
  exact (mul_le_mul_of_nonneg_left hs (pow_nonneg
    (inv_nonneg.mpr (mul_nonneg hκ (mul_nonneg hb hh.le))) q)).trans_eq (mul_comm _ _)

omit [BorelSpace P] in
theorem parameterDirectionalDensityCost_le_inverse_scale
    (μ : Measure P) (ρ : P → ℂ) (v : P) {κ h b c D : ℝ}
    (hh : 0 < h) (hb : 0 < b) (hb1 : b ≤ 1) (hc : 0 < c)
    (hκ : c * h ≤ κ) (hD : 0 ≤ D)
    (hder : ∀ a < 4, parameterDirectionalDensityDerivativeL1 μ ρ v a ≤ D * h⁻¹ ^ a)
    (q : ℕ) :
    parameterDirectionalDensityCost μ ρ v κ (b * h) q ≤
      4 * D * (c * b)⁻¹ ^ q * h⁻¹ ^ (2 * q) := by
  have hκpos := (mul_pos hc hh).trans_le hκ
  have hbnd := parameterDirectionalDensityCost_le_of_scaled_derivatives
    μ ρ v hκpos.le hh hb.le hb1 hD hder q
  have hprod := mul_le_mul_of_nonneg_right hκ (mul_nonneg hb.le hh.le)
  have hinv := (inv_le_inv₀ (mul_pos hκpos (mul_pos hb hh))
    (mul_pos (mul_pos hc hh) (mul_pos hb hh))).mpr hprod
  have hpow := pow_le_pow_left₀ (by positivity) hinv q
  have he : ((c * h) * (b * h))⁻¹ ^ q = (c * b)⁻¹ ^ q * h⁻¹ ^ (2 * q) := by
    have hfactor : (c * h) * (b * h) = (c * b) * h ^ 2 := by ring
    rw [hfactor, mul_inv_rev, mul_pow, inv_pow, pow_mul]
    ring
  exact hbnd.trans ((mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hD)).trans_eq
    (by rw [he]; ring))

end HighDimensionalNeumannPolya
