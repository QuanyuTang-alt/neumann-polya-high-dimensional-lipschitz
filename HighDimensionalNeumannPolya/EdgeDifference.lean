module

public import HighDimensionalNeumannPolya.EdgeDerivative
public import HighDimensionalNeumannPolya.LogEdgeIntegral

/-!
Uniform two-point differences for the actual regularized square root.
The sharp endpoint and every positive regularization share the same
square-root-edge bound.
-/

@[expose] public noncomputable section

open Set

namespace HighDimensionalNeumannPolya

theorem sqrt_le_twice_sqrt {x z : ℝ} (hx : 0 < x) (hz : x / 2 ≤ z) :
    Real.sqrt x ≤ 2 * Real.sqrt z := by
  have hz0 : 0 < z := by linarith only [hx, hz]
  nlinarith only [Real.sq_sqrt hx.le, Real.sq_sqrt hz0.le,
    Real.sqrt_nonneg x, Real.sqrt_nonneg z, hz, hx]

namespace FrozenTrial

theorem abs_cutoffRoot_difference_le_sqrt {a x y : ℝ} (hy : y ≤ x) :
    |cutoffRoot a x - cutoffRoot a y| ≤ Real.sqrt x := by
  have hxle := cutoffRoot_le_sqrt a x
  have hyle := (cutoffRoot_le_sqrt a y).trans (Real.sqrt_le_sqrt hy)
  rw [abs_le]
  constructor <;> linarith only [hxle, hyle, cutoffRoot_nonneg a x, cutoffRoot_nonneg a y]

theorem cutoffRoot_difference_sq_le_size {a x y : ℝ} (hx : 0 < x) (hy : y ≤ x) :
    (cutoffRoot a x - cutoffRoot a y) ^ 2 ≤ x := by
  have h := abs_cutoffRoot_difference_le_sqrt (a := a) hy
  nlinarith only [h, abs_nonneg (cutoffRoot a x - cutoffRoot a y),
    Real.sqrt_nonneg x, sq_abs (cutoffRoot a x - cutoffRoot a y), Real.sq_sqrt hx.le]

theorem norm_cutoffRoot_difference_near_le {a x y : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hy : y ≤ x) (hynear : x / 2 ≤ y) :
    ‖cutoffRoot a x - cutoffRoot a y‖ ≤
      (2 * edgeDerivativeConstant / Real.sqrt x) * ‖x - y‖ := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hK : 0 ≤ edgeDerivativeConstant := zero_le_one.trans one_le_edgeDerivativeConstant
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Icc y x) (f := cutoffRoot a)
    (fun z hz => (cutoffRoot_hasDerivAt (by linarith only [hx, hynear, hz.1])).differentiableAt)
    _ (convex_Icc y x) ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩
  intro z hz
  have hz0 : 0 < z := by linarith only [hx, hynear, hz.1]
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  apply (norm_deriv_cutoffRoot_le ha hz0).trans
  apply (div_le_div_iff₀ hsz hsx).mpr
  have h := mul_le_mul_of_nonneg_left
    (sqrt_le_twice_sqrt hx (hynear.trans hz.1)) hK
  nlinarith only [h]

theorem cutoffRoot_difference_sq_le_derivative {a x y : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hy : y ≤ x) :
    (cutoffRoot a x - cutoffRoot a y) ^ 2 ≤
      4 * edgeDerivativeConstant ^ 2 * ((x - y) ^ 2 / x) := by
  have hK : 1 ≤ edgeDerivativeConstant := one_le_edgeDerivativeConstant
  have hKsq : 1 ≤ edgeDerivativeConstant ^ 2 := by nlinarith only [hK]
  by_cases hynear : x / 2 ≤ y
  · have h := norm_cutoffRoot_difference_near_le ha hx hy hynear
    have hsq := mul_self_le_mul_self (norm_nonneg _) h
    simp only [Real.norm_eq_abs, ← sq, sq_abs, mul_pow, div_pow, Real.sq_sqrt hx.le] at hsq
    exact hsq.trans_eq (by ring)
  · have hsize := cutoffRoot_difference_sq_le_size (a := a) hx hy
    have hdist : x ^ 2 / 4 ≤ (x - y) ^ 2 := by
      nlinarith only [hx, le_of_not_ge hynear, sq_nonneg (x / 2 - y)]
    have hdist' : x ≤ 4 * ((x - y) ^ 2 / x) := by
      have h : x ^ 2 ≤ 4 * (x - y) ^ 2 := by linarith only [hdist]
      have hh : x ≤ (4 * (x - y) ^ 2) / x :=
        (le_div_iff₀ hx).mpr (by nlinarith only [h])
      exact hh.trans_eq (by ring)
    have hpos : 0 ≤ (x - y) ^ 2 / x := div_nonneg (sq_nonneg _) hx.le
    exact hsize.trans (hdist'.trans (by nlinarith only [hKsq, hpos]))

theorem cutoffRoot_difference_sq_le_edge {a x y : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hy : y ≤ x) :
    (cutoffRoot a x - cutoffRoot a y) ^ 2 ≤
      (4 * edgeDerivativeConstant ^ 2) * edgeMinimum (x - y) x := by
  have hK := one_le_edgeDerivativeConstant
  have hKsq : 1 ≤ 4 * edgeDerivativeConstant ^ 2 := by nlinarith only [hK]
  rw [edgeMinimum, mul_min_of_nonneg _ _ (by positivity : 0 ≤ 4 * edgeDerivativeConstant ^ 2)]
  apply le_min
  · exact (cutoffRoot_difference_sq_le_size hx hy).trans
      (le_mul_of_one_le_left hx.le hKsq)
  · exact cutoffRoot_difference_sq_le_derivative ha hx hy

end FrozenTrial

end HighDimensionalNeumannPolya
