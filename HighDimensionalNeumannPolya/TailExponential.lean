module

public import HighDimensionalNeumannPolya.SharpPlaneMoment
public import HighDimensionalNeumannPolya.RealCommutatorHeat

/-! A compact heat multiplier. A sharp outer cutoff suffices here
because no derivative of this multiplier is needed. -/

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

theorem exp_unit (hs : 0 ≤ s) : 0 ≤ 1 - Real.exp (-s) ∧ 1 - Real.exp (-s) ≤ s :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)),
    by linarith only [Real.add_one_le_exp (-s)]⟩

theorem exp_weight (s : ℝ) : Real.exp (-s) * (1+s) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) (Real.exp_pos (-s)).le
  rwa [← Real.exp_add,neg_add_cancel,Real.exp_zero,add_comm s] at h

theorem exp_secant_aux (hs : 0 ≤ s) (ht : s ≤ t) :
    |Real.exp (-s) - Real.exp (-t)| * (1+t) ≤ 2 * |s-t| := by
  have ht' : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (neg_le_neg ht)
  rw [abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonpos (sub_nonpos.mpr ht)]
  have he : Real.exp (-s) - Real.exp (-t) = Real.exp (-s) * (1-Real.exp (-(t-s))) := by
    rw [mul_sub,mul_one,← Real.exp_add,show -s + -(t-s) = -t by ring]
  have h₁ : (Real.exp (-s) - Real.exp (-t)) * (1+s) ≤ t-s := by
    rw [he,mul_right_comm]
    exact (mul_le_mul (exp_weight s) (exp_unit (sub_nonneg.mpr ht)).2
      (exp_unit (sub_nonneg.mpr ht)).1 zero_le_one).trans_eq (one_mul _)
  have h₂ : (Real.exp (-s) - Real.exp (-t)) * (t-s) ≤ t-s :=
    mul_le_of_le_one_left (sub_nonneg.mpr ht)
      ((sub_le_self _ (Real.exp_pos _).le).trans (sub_nonneg.mp (exp_unit hs).1))
  linarith only [h₁,h₂]

theorem exp_secant (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.exp (-s) - Real.exp (-t)| * (1+t) ≤ 2 * |s-t| := by
  rcases le_total s t with h|h
  · exact exp_secant_aux hs h
  rw [abs_sub_comm,abs_sub_comm s]
  exact (mul_le_mul_of_nonneg_left (by linarith : 1+t ≤ 1+s)
    (abs_nonneg _)).trans (exp_secant_aux ht h)

def cutoff (b : ℝ) := 1 / b^2

def Y (b s : ℝ) : ℝ :=
  if s < cutoff b then Real.exp (-(b * max s 0)) else 0

theorem Y_mem (hb : 0 < b) (s : ℝ) : Y b s ∈ Icc (0:ℝ) 1 := by
  unfold Y
  split
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem cut_le (hb : 0 < b) (h : ¬ s < cutoff b) : 1 ≤ b * (b * max s 0) := by
  have he : 1 / b^2 ≤ max s 0 := (le_of_not_gt h).trans (le_max_left _ _)
  rw [div_le_iff₀ (by positivity)] at he
  exact he.trans_eq (by ring)

theorem Y_diff (hb : 0 < b) (hb' : b ≤ 1) (s : ℝ) :
    1 - Y b s ≤ b * max s 0 ∧ |Y b s - Real.exp (-(b * max s 0))| ≤ b := by
  unfold Y
  split
  · exact ⟨(exp_unit (by positivity)).2,by simp only [sub_self,abs_zero,hb.le]⟩
  next h =>
    have hl := cut_le hb h
    rw [zero_sub,abs_neg,abs_of_pos (Real.exp_pos _),sub_zero]
    have hk := hl.trans (mul_le_of_le_one_left (by positivity) hb')
    refine ⟨hk,?_⟩
    have ha := mul_le_mul_of_nonneg_left hl (Real.exp_pos (-(b * max s 0))).le
    have hm := mul_le_mul_of_nonneg_left (exp_weight (b * max s 0)) hb.le
    nlinarith only [ha,hm,mul_nonneg hb.le (Real.exp_pos (-(b * max s 0))).le]

end TailHeat
end HighDimensionalNeumannPolya
