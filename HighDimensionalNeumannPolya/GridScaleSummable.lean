module

public import HighDimensionalNeumannPolya.GridLevel
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Summability of the final angular and radial scale budget. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

theorem GridLevel.scale_geometric (e : GridLevel) :
    e.scale ≤ (3/4:ℝ)^e.1 * ((3/4:ℝ)^e.2.1 * (1/2:ℝ)^e.2.2) := by
  rw [GridLevel.scale, level, dyadicScale_add_eq_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (dyadicScale_pos _).le
  let m := max e.1 e.2.1
  have h₁ : (3/4:ℝ)^m ≤ (3/4:ℝ)^e.1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
  have h₂ : (3/4:ℝ)^m ≤ (3/4:ℝ)^e.2.1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
  apply le_trans _ (mul_le_mul h₁ h₂ (by positivity) (by positivity))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) m

theorem GridLevel.scale_summable : Summable (fun e : GridLevel => e.scale) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have h' := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hpos : 0 ≤ fun n : ℕ => (3/4:ℝ)^n := fun _ => by change 0 ≤ (_:ℝ)^_; positivity
  have hpos' : 0 ≤ fun n : ℕ => (1/2:ℝ)^n := fun _ => by change 0 ≤ (_:ℝ)^_; positivity
  have hp := h.mul_of_nonneg h' hpos hpos'
  exact Summable.of_nonneg_of_le (fun e => e.scale_pos.le) GridLevel.scale_geometric
    (h.mul_of_nonneg hp hpos (fun e => mul_nonneg (hpos _) (hpos' _)))

def gridScaleTotal := ∑' e : GridLevel, e.scale

theorem gridScaleTotal_pos : 0 < gridScaleTotal :=
  GridLevel.scale_summable.tsum_pos (fun e => e.scale_pos.le) (0,0,0)
    (GridLevel.scale_pos (0,0,0))

end HighDimensionalNeumannPolya
