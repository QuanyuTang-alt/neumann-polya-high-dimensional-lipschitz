module

public import HighDimensionalNeumannPolya.SharpRadialMoment
public import HighDimensionalNeumannPolya.MidpointOverlap

/-!
The sharp autocorrelation bound for the positive part of the shell.
All frequency shifts here are in mathlib coordinates, so their physical
length is `2π ‖v‖`.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem integral_positiveShell_sq_shift_le (hd : 0 < d) {m : ℝ} (hm : 0 ≤ m) :
    (∫ ξ, positiveShell d (-m) ξ ^ 2) ≤
      Real.exp (-m) * ∫ ξ, positiveShell d 0 ξ ^ 2 := by
  let p := (d : ℝ) / 2
  have hp : 0 < p := by unfold p; positivity
  by_cases h : 0 < p + -m
  · have hpow : (p + -m) ^ p ≤ Real.exp (-m) * p ^ p := by
      have hr : (p + -m) / p ≤ Real.exp (-m / p) := by
        rw [add_div, div_self hp.ne', add_comm]
        exact Real.add_one_le_exp _
      have hr' := Real.rpow_le_rpow (div_nonneg h.le hp.le) hr hp.le
      rw [Real.div_rpow h.le hp.le, ← Real.exp_mul, div_mul_cancel₀ _ hp.ne',
        div_le_iff₀ (by positivity : 0 < p ^ p)] at hr'
      exact hr'
    rw [integral_positiveShell_sq_of_pos hd _ h, integral_positiveShell_sq_of_pos hd 0
      (by positivity), add_zero]
    change ((2 * Real.pi) ^ d)⁻¹ * omega d * (p + -m) ^ p *
      (2 * (p + -m) ^ 2 / ((p + 1) * (p + 2))) ≤ _
    have hw := omega_pos d
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h.le (show p + -m ≤ p by linarith) 2) (by norm_num : (0:ℝ) ≤ 2))
          (by positivity : 0 ≤ (p + 1) * (p + 2))) (by positivity) (by positivity)).trans_eq ?_
    unfold p
    ring
  · have heq (ξ : Point d) : positiveShell d (-m) ξ = 0 :=
      max_eq_right ((shellX_le d (-m) ξ).trans (le_of_not_gt h))
    simp only [heq, zero_pow (by decide : 2 ≠ 0), integral_zero]
    exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => sq_nonneg _)

theorem positiveShell_mul_shift_le (v ξ : Point d) :
    positiveShell d 0 ξ * positiveShell d 0 (ξ + v) ≤
      positiveShell d (-(momentumLength v ^ 2 / 4)) (ξ + (1 / 2 : ℝ) • v) ^ 2 := by
  have hmid : shellX d (-(momentumLength v ^ 2 / 4)) (ξ + (1 / 2 : ℝ) • v) =
      (shellX d 0 ξ + shellX d 0 (ξ + v)) / 2 := by
    rw [← shellX_midpoint]
    unfold shellX
    ring
  unfold positiveShell
  rw [hmid]
  by_cases hx : 0 < shellX d 0 ξ
  · by_cases hy : 0 < shellX d 0 (ξ + v)
    · rw [max_eq_left hx.le, max_eq_left hy.le, max_eq_left (by positivity)]
      nlinarith only [sq_nonneg (shellX d 0 ξ - shellX d 0 (ξ + v))]
    · rw [max_eq_right (le_of_not_gt hy), mul_zero]
      exact sq_nonneg _
  · rw [max_eq_right (le_of_not_gt hx), zero_mul]
    exact sq_nonneg _

def positiveShellOverlap (v : Point d) : ℝ :=
  ∫ ξ, positiveShell d 0 ξ * positiveShell d 0 (ξ + v)

theorem integrable_positiveShell_mul_shift (v : Point d) :
    Integrable (fun ξ => positiveShell d 0 ξ * positiveShell d 0 (ξ + v)) :=
  ((continuous_positiveShell d 0).mul ((continuous_positiveShell d 0).comp
    (continuous_id.add (continuous_const (y := v))))).integrable_of_hasCompactSupport
    (hasCompactSupport_positiveShell d 0).mul_right

theorem positiveShellOverlap_le (hd : 0 < d) (v : Point d) :
    positiveShellOverlap v ≤ heatSymbol (1 / 4) v * ∫ ξ, positiveShell d 0 ξ ^ 2 := by
  have hi := (integrable_positiveShell_sq d (-(momentumLength v ^ 2 / 4))).comp_add_right
    ((1 / 2 : ℝ) • v)
  have h := integral_mono (integrable_positiveShell_mul_shift v) hi (positiveShell_mul_shift_le v)
  rw [integral_add_right_eq_self (fun ξ => positiveShell d (-(momentumLength v ^ 2 / 4)) ξ ^ 2)
    ((1 / 2 : ℝ) • v)] at h
  rw [heatSymbol_eq_momentumLength, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    show -(1 / 4 : ℝ) * momentumLength v ^ 2 = -(momentumLength v ^ 2 / 4) by ring]
  exact h.trans (integral_positiveShell_sq_shift_le hd (by positivity))

end HighDimensionalNeumannPolya
