module

public import HighDimensionalNeumannPolya.SmoothLinearTrace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A smooth test whose derivative has compact support is bounded. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ContDiff

namespace HighDimensionalNeumannPolya

theorem smoothTest_bounded {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) :
    ∃ b : ℝ≥0, ∀ x, ‖f x‖ ≤ b := by
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  have hi : Integrable (deriv f) := hf'.continuous.integrable_of_hasCompactSupport hcomp
  let b : ℝ≥0 := ⟨(∫ y, ‖deriv f y‖) + ‖f 0‖, by positivity⟩
  refine ⟨b, fun x => ?_⟩
  have he : (∫ y in (0 : ℝ)..x, deriv f y) = f x - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => ((contDiff_infty_iff_deriv.mp hf).1 y).hasDerivAt)
      hi.intervalIntegrable
  have hb : ‖f x - f 0‖ ≤ ∫ y, ‖deriv f y‖ := by
    rw [← he]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_le_integral hi.norm (Filter.Eventually.of_forall fun y => norm_nonneg _))
  calc
    ‖f x‖ = ‖(f x - f 0) + f 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - f 0‖ + ‖f 0‖ := norm_add_le _ _
    _ ≤ b := add_le_add hb (le_refl ‖f 0‖)

theorem smoothTest_zero_of_deriv_zero {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) {β : ℝ} (hβ : 0 ≤ β)
    (hzero : ∀ y, y ≤ β → deriv f y = 0) {x : ℝ} (hx : x ≤ β) : f x = 0 := by
  have hi : Integrable (deriv f) :=
    (contDiff_infty_iff_deriv.mp hf).2.continuous.integrable_of_hasCompactSupport hcomp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := x)
    (fun y _ => ((contDiff_infty_iff_deriv.mp hf).1 y).hasDerivAt) hi.intervalIntegrable
  have hz : (∫ y in (0 : ℝ)..x, deriv f y) = 0 := by
    calc
      _ = ∫ y in (0 : ℝ)..x, (0 : ℂ) :=
        intervalIntegral.integral_congr (fun y hy => hzero y (hy.2.trans (max_le hβ hx)))
      _ = 0 := by simp only [intervalIntegral.integral_zero]
  rw [hz, hf₀, sub_zero] at he
  exact he.symm

end HighDimensionalNeumannPolya
