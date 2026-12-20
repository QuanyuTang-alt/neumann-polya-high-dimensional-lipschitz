module

public import HighDimensionalNeumannPolya.ShellProfiles
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
The square moment of the unregularized positive energy shell.
The exponent is real, so the computation also covers odd dimensions.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

/-- The positive part of the unregularized shell in Fourier coordinates. -/
def positiveShell (d : ℕ) (t : ℝ) (ξ : Point d) : ℝ := max (shellX d t ξ) 0

theorem positiveShell_nonneg {d : ℕ} (t : ℝ) (ξ : Point d) : 0 ≤ positiveShell d t ξ :=
  le_max_right _ _

theorem continuous_positiveShell (d : ℕ) (t : ℝ) : Continuous (positiveShell d t) :=
  (continuous_shellX d t).max continuous_const

theorem hasCompactSupport_positiveShell (d : ℕ) (t : ℝ) :
    HasCompactSupport (positiveShell d t) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point d) (shellSupportRadius d t)) ?_
  intro ξ hξ
  apply shellX_pos_mem_closedBall
  by_contra! hn
  exact hξ (max_eq_right hn)

theorem integrable_positiveShell_sq (d : ℕ) (t : ℝ) :
    Integrable (fun ξ => positiveShell d t ξ ^ 2) := by
  simp_rw [sq]
  exact ((continuous_positiveShell d t).mul (continuous_positiveShell d t)).integrable_of_hasCompactSupport
    (hasCompactSupport_positiveShell d t).mul_right

theorem integral_positiveShell_radial {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    (∫ r in Ioi (0 : ℝ), r ^ (p - 1) * max (a - r) 0 ^ 2) =
      a ^ p * a ^ 2 * 2 / (p * (p + 1) * (p + 2)) := by
  have h1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
    (show -1 < p - 1 by linarith)
  have h2 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
    (show -1 < p by linarith)
  have h3 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
    (show -1 < p + 1 by linarith)
  calc
    _ = ∫ r in (0 : ℝ)..a, (a ^ 2 * r ^ (p - 1) - 2 * a * r ^ p) + r ^ (p + 1) := by
      rw [intervalIntegral.integral_of_le ha.le, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun r => by
        by_cases hr : 0 < r
        · rw [indicator_of_mem hr]
          by_cases hra : r ≤ a
          · rw [indicator_of_mem (show r ∈ Ioc (0 : ℝ) a from ⟨hr, hra⟩),
              max_eq_left (sub_nonneg.mpr hra), Real.rpow_add_one hr.ne',
              Real.rpow_sub_one hr.ne']
            field_simp
            ring
          · rw [indicator_of_notMem (show r ∉ Ioc (0 : ℝ) a from fun h => hra h.2),
              max_eq_right (sub_nonpos.mpr (le_of_not_ge hra))]
            ring
        · rw [indicator_of_notMem hr,
            indicator_of_notMem (show r ∉ Ioc (0 : ℝ) a from fun h => hr h.1)]
    _ = _ := by
      rw [intervalIntegral.integral_add ((h1.const_mul _).sub (h2.const_mul _)) h3,
        intervalIntegral.integral_sub (h1.const_mul _) (h2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (show -1 < p - 1 by linarith)),
        integral_rpow (Or.inl (show -1 < p by linarith)),
        integral_rpow (Or.inl (show -1 < p + 1 by linarith)), sub_add_cancel,
        Real.zero_rpow hp.ne', Real.zero_rpow (by positivity : p + 1 ≠ 0),
        Real.zero_rpow (by positivity : p + 1 + 1 ≠ 0),
        Real.rpow_add_one ha.ne' (p + 1), Real.rpow_add_one ha.ne' p]
      field_simp
      ring

/-- Coefficient of the variance gain, tending to two in high dimension. -/
def varianceFactor (p : ℝ) : ℝ := 2 * p ^ 2 / ((p + 1) * (p + 2))

theorem integral_positiveShell_sq_of_pos {d : ℕ} (hd : 0 < d) (t : ℝ)
    (ht : 0 < (d : ℝ) / 2 + t) :
    (∫ ξ, positiveShell d t ξ ^ 2) = ((2 * Real.pi) ^ d)⁻¹ * omega d *
      ((d : ℝ) / 2 + t) ^ ((d : ℝ) / 2) *
        (2 * ((d : ℝ) / 2 + t) ^ 2 / (((d : ℝ) / 2 + 1) * ((d : ℝ) / 2 + 2))) := by
  have hp : 0 < (d : ℝ) / 2 := by positivity
  have hs := integral_sub_left_Ioi_zero ((d : ℝ) / 2 + t)
    (fun r => ((d : ℝ) / 2 + t - r) ^ ((d : ℝ) / 2 - 1) * max r 0 ^ 2)
  simp only [sub_sub_cancel, integral_positiveShell_radial hp ht] at hs
  unfold positiveShell
  rw [integral_shellX hd t (fun x => max x 0 ^ 2), ← hs]
  generalize (d : ℝ) / 2 = p at hp ⊢
  field_simp

theorem integral_positiveShell_sq {d : ℕ} (hd : 0 < d) :
    (∫ ξ, positiveShell d 0 ξ ^ 2) =
      varianceFactor ((d : ℝ) / 2) * weyl d 1 ((d : ℝ) / 2) := by
  rw [integral_positiveShell_sq_of_pos hd 0 (by positivity), add_zero,
    varianceFactor, weyl_halfDimension]
  ring

end HighDimensionalNeumannPolya
