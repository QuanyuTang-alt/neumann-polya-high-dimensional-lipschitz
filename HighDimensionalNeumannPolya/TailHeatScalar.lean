module

public import HighDimensionalNeumannPolya.TailExponential

/-! Two displacement ranges for the compact heat symbol. -/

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
namespace TailHeat
variable {b s r x t : ℝ}

theorem small (hb : 0 < b) (hb' : b ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : 0 ≤ x) (t : ℝ) :
    (Y b (r^2 + 2*r*t - x) - Real.exp (-(b*r^2)))^2 ≤
      80 * b * (1 + x^2 + t^2) * r^2 := by
  let s := r^2+2*r*t-x
  have he : max s 0 ≤ r + 2*r*|t| := by
    apply max_le _ (by positivity)
    dsimp [s]
    nlinarith only [hx, mul_le_mul_of_nonneg_left (le_abs_self t) hr,
      mul_le_mul_of_nonneg_left hr' hr]
  have ha : |Y b s - Real.exp (-(b*r^2))| ≤ b*r*(2+2*|t|) := by
    refine (abs_sub_le (Y b s) 1 _).trans ?_
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Y_mem hb s).2),
      abs_of_nonneg (exp_unit (by positivity)).1]
    refine (add_le_add ((Y_diff hb hb' s).1.trans (mul_le_mul_of_nonneg_left he hb.le))
      (exp_unit (by positivity)).2).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr' hr) hb.le]
  have hh : (2 + 2*|t|)^2 ≤ 80 * (1+x^2+t^2) := by
    nlinarith only [sq_nonneg (1-|t|),sq_abs t,sq_nonneg x,sq_nonneg t]
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans ?_
  rw [mul_pow,mul_pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (show b^2 ≤ b by nlinarith) (sq_nonneg r))
    hh (sq_nonneg _) (by positivity)).trans_eq (by ring)

theorem secant_sq (hb : 0 < b) (hb' : b ≤ 1) (r x t : ℝ) :
    (Real.exp (-(b * max (r^2+2*r*t-x) 0)) - Real.exp (-(b*r^2)))^2 ≤
      32*b*t^2 + 8*b*x^2 := by
  let s := r^2+2*r*t-x
  let D := Real.exp (-(b * max s 0)) - Real.exp (-(b*r^2))
  have hs : |D| *(1+b*r^2) ≤ 2 * (b * |2*r*t-x|) := by
    refine (exp_secant (by positivity) (by positivity)).trans ?_
    rw [← mul_sub,abs_mul,abs_of_pos hb]
    have h := abs_max_sub_max_le_abs s (r^2) 0
    rw [max_eq_left (sq_nonneg r),show s-r^2 = 2*r*t-x by unfold s;ring] at h
    gcongr
  have hh : D^2*(1+b*r^2) ≤ 4*b^2*(2*r*t-x)^2 := by
    have h := pow_le_pow_left₀ (by positivity) hs 2
    rw [mul_pow,sq_abs,mul_pow,mul_pow,sq_abs] at h
    exact (mul_le_mul_of_nonneg_left (show 1+b*r^2 ≤ (1+b*r^2)^2 by
      nlinarith only [show 0 ≤ b*r^2 by positivity,sq_nonneg (b*r^2)]) (sq_nonneg D)).trans
        (h.trans_eq (by ring))
  apply (mul_le_mul_iff_left₀ (show 0 < 1+b*r^2 by positivity)).mp
  refine hh.trans ?_
  have h : (2*r*t-x)^2 ≤ 8*r^2*t^2+2*x^2 := by nlinarith only [sq_nonneg (2*r*t+x)]
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg b),
    mul_le_mul_of_nonneg_right (show b^2 ≤ b by nlinarith) (sq_nonneg x),
    show 0 ≤ b*t^2 by positivity,show 0 ≤ b^2*x^2*r^2 by positivity]

theorem large (hb : 0 < b) (hb' : b ≤ 1) (r x t : ℝ) :
    (Y b (r^2+2*r*t-x) - Real.exp (-(b*r^2)))^2 ≤
      80*b*(1+x^2+t^2) := by
  let s := r^2+2*r*t-x
  let z := Real.exp (-(b * max s 0))
  have ha := pow_le_pow_left₀ (abs_nonneg _) (Y_diff hb hb' s).2 2
  rw [sq_abs] at ha
  change (Y b s - z)^2 ≤ b^2 at ha
  have hc : (z - Real.exp (-(b*r^2)))^2 ≤ 32*b*t^2 + 8*b*x^2 := secant_sq hb hb' r x t
  change (Y b s - _)^2 ≤ _
  nlinarith only [ha,hc,sq_nonneg (Y b s - z - (z - Real.exp (-(b*r^2)))),
    show b^2 ≤ b by nlinarith,hb,show 0 ≤ b*t^2 by positivity,show 0 ≤ b*x^2 by positivity]

end TailHeat
end HighDimensionalNeumannPolya
