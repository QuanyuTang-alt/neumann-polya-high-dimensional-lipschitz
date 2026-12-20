module

public import HighDimensionalNeumannPolya.TailBins

/-! On a mixed pair use the upper endpoint of the exterior cell.
The scalar error is bounded both by the inner energy and by the
cell width. Far outside the shell the displacement itself is large. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {q : ℝ} {Ω : Opens (Point d)}
namespace TailComm
variable {T δ M : ℝ}
variable {x y : ℝ} {n j : ℕ}

theorem residual_mixed (δ : ℝ) (n : ℕ) (hx : 0 < x) (hy : y ≤ 0) :
    residual δ n x y = (x-y)*coeff δ n x y - x := by
  rw [residual,max_eq_left hx.le,max_eq_right hy,inside,inside,ite_eq_left hx,
    ite_eq_right (not_lt.mpr hy),coeff_pos δ n y hx]
  ring

theorem near (hδ : 0 < δ) (hx : 0 < x) (hy : y ≤ 0) (hs : -y < width δ n) :
    |residual δ n x y| ≤ x ∧ |residual δ n x y| ≤ δ^2 := by
  obtain ⟨j,hj,hj',he⟩ := coeff_eq hδ x hy hs
  let a := ((j:ℝ)+1)*δ^2
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ a+y := by change -y < a at hj';linarith
  have hc : a+y ≤ δ^2 := by unfold a;linarith
  have hh : residual δ n x y = -(x/(x+a)*(a+y)) := by
    rw [residual_mixed δ n hx hy,he,fraction,ite_eq_left hx]
    change (x-y)*(x/(x+a))-x = _
    field_simp
    ring
  rw [hh,abs_neg,abs_of_nonneg (by positivity)]
  have hn : x/(x+a) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hy,hx]) hx.le
  exact (mul_le_of_le_one_left hb hn).trans hc

variable {r z : ℝ}

theorem shift_sq (hr : 0 ≤ r) (hr' : r ≤ 1) (z : ℝ) :
    (r^2+2*r*z)^2 ≤ 8*r^2*(1+z^2) := by
  have h : r^2 ≤ 1 := pow_le_one₀ hr hr'
  rw [show r^2+2*r*z = r*(r+2*z) by ring,mul_pow,
    mul_comm 8,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [sq_nonneg (r-2*z),h]

theorem large_shift (hδ : 0 < δ) (hδ' : δ ≤ 1) (hr : 0 ≤ r)
    (h : 1 ≤ δ*(r^2+2*r*z)) : 1 ≤ 8*r^2*(1+z^2)*δ := by
  rcases le_total r 1 with ht|ht
  · have he := pow_le_pow_left₀ zero_le_one h 2
    rw [one_pow,mul_pow] at he
    rw [mul_comm _ δ]
    exact he.trans (mul_le_mul (show δ^2 ≤ δ by nlinarith) (shift_sq hr ht z)
      (sq_nonneg _) hδ.le)
  rw [mul_comm _ δ]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
  have hn : 1 ≤ r^2 := by nlinarith
  nlinarith only [sq_nonneg (r-z),sq_nonneg r,
    mul_le_mul_of_nonneg_right hn (sq_nonneg z),sq_nonneg (r*z)]

theorem near_sq (hδ : 0 < δ) (hδ' : δ ≤ 1) (hr : 0 ≤ r)
    (hx : 0 < x) (hy : y ≤ 0) (hs : -y < width δ n) (he : x-y = r^2+2*r*z) :
    residual δ n x y ^ 2 ≤ 8*r^2*(1+z^2)*(strip δ x + δ*outer x) := by
  obtain ⟨ha,hb⟩ := near hδ hx hy hs
  have hn : 1 ≤ outer x := (le_add_of_nonneg_right hx.le).trans (outer_pos hx)
  have hh : δ ≤ strip δ x + δ*outer x :=
    (le_mul_of_one_le_right hδ.le hn).trans (le_add_of_nonneg_left ((strip_mask δ).nonneg _))
  rw [← sq_abs (residual _ _ _ _)]
  rcases le_total r 1 with ht|ht
  · have hu : x^2 ≤ 8*r^2*(1+z^2) := by
      refine (pow_le_pow_left₀ hx.le (show x ≤ r^2+2*r*z by linarith) 2).trans (shift_sq hr ht z)
    rcases lt_or_ge x δ with h|h
    · refine ((pow_le_pow_left₀ (abs_nonneg _) ha 2).trans hu).trans ?_
      apply le_mul_of_one_le_right (by positivity)
      rw [strip,indicator_of_mem (show x ∈ Ioo 0 δ from ⟨hx,h⟩)]
      exact le_add_of_nonneg_right (by positivity)
    refine (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans ?_
    rw [sq (δ^2)]
    exact mul_le_mul ((pow_le_pow_left₀ hδ.le h 2).trans hu)
      ((show δ^2 ≤ δ by nlinarith).trans hh) (sq_nonneg _) (by positivity)
  refine (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans ?_
  have h₁ : δ^2 ≤ δ := by nlinarith
  rw [sq (δ^2)]
  exact mul_le_mul (by nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg z)])
    (h₁.trans hh) (sq_nonneg _) (by positivity)

theorem far_sq (hδ : 0 < δ) (hδ' : δ ≤ 1) (hn : 1 ≤ δ*width δ n)
    (hr : 0 ≤ r) (hx : 0 < x) (hy : y ≤ 0) (hs : width δ n ≤ -y)
    (he : x-y = r^2+2*r*z) :
    residual δ n x y ^ 2 ≤ 8*r^2*(1+z^2)*(strip δ x + δ*outer x) := by
  have h₁ := large_shift hδ hδ' hr
    (hn.trans (mul_le_mul_of_nonneg_left (by linarith : width δ n ≤ r^2+2*r*z) hδ.le))
  have h₂ : x^2 ≤ outer x := by
    rw [outer,positiveShellProfile,indicator_of_mem hx,sub_zero]
    exact (pow_le_pow_left₀ hx.le (le_add_of_nonneg_left zero_le_one) 2).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hx.le) (by decide))
  rw [residual_mixed δ n hx hy,coeff_out x hs,mul_zero,zero_sub,neg_sq]
  refine (h₂.trans (le_mul_of_one_le_left (outer_nonneg _) h₁)).trans ?_
  rw [mul_assoc _ δ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ((strip_mask δ).nonneg _)) (by positivity)

theorem mixed_sq (hδ : 0 < δ) (hδ' : δ ≤ 1) (hn : 1 ≤ δ*width δ n)
    (hr : 0 ≤ r) (hx : 0 < x) (hy : y ≤ 0) (he : x-y = r^2+2*r*z) :
    residual δ n x y ^ 2 ≤ 8*r^2*(1+z^2)*(strip δ x + δ*outer x) := by
  rcases lt_or_ge (-y) (width δ n) with h|h
  · exact near_sq hδ hδ' hr hx hy h he
  exact far_sq hδ hδ' hn hr hx hy h he

end TailComm
end HighDimensionalNeumannPolya
