module

public import HighDimensionalNeumannPolya.FrequencyWeight
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
An explicit smooth choice of the manuscript's cutoff weights. The
square-root cutoff vanishes up to `a / 2` and is the exact square root
from `a` onwards. Its classical counting condition is proved here.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya.FrozenTrial

def cutoffRoot (a x : ℝ) : ℝ :=
  Real.sqrt x * Real.smoothTransition (2 * x / a - 1)

theorem cutoffRoot_nonneg (a x : ℝ) : 0 ≤ cutoffRoot a x :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.smoothTransition.nonneg _)

theorem cutoffRoot_zero {a x : ℝ} (ha : 0 < a) (hx : x ≤ a / 2) :
    cutoffRoot a x = 0 := by
  have ht : 2 * x / a - 1 ≤ 0 := by
    have hdiv : 2 * x / a ≤ 1 := (div_le_iff₀ ha).mpr (by linarith)
    linarith
  rw [cutoffRoot, Real.smoothTransition.zero_of_nonpos ht, mul_zero]

theorem cutoffRoot_eq_sqrt {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    cutoffRoot a x = Real.sqrt x := by
  have ht : 1 ≤ 2 * x / a - 1 := by
    have hdiv : 2 ≤ 2 * x / a := (le_div_iff₀ ha).mpr (by linarith)
    linarith
  rw [cutoffRoot, Real.smoothTransition.one_of_one_le ht, mul_one]

theorem cutoffRoot_sq {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    cutoffRoot a x ^ 2 = x := by
  rw [cutoffRoot_eq_sqrt ha hx, Real.sq_sqrt (ha.le.trans hx)]

theorem cutoffRoot_le_sqrt (a x : ℝ) :
    cutoffRoot a x ≤ Real.sqrt x :=
  mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.smoothTransition.le_one _)

theorem cutoffRoot_continuous (a : ℝ) : Continuous (cutoffRoot a) :=
  Real.continuous_sqrt.mul (Real.smoothTransition.continuous.comp (by fun_prop))

theorem cutoffRoot_contDiff {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (cutoffRoot a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds (by positivity : (0 : ℝ) < a / 2)] with y hy
    exact cutoffRoot_zero ha hy.le
  · exact (Real.contDiffAt_sqrt hx).mul
      (Real.smoothTransition.contDiffAt.comp x (by fun_prop))

def cutoffH (a x : ℝ) : ℝ := cutoffRoot a x ^ 2

def cutoffM (a x : ℝ) : ℝ := 2 * x * cutoffH a x - cutoffH a x ^ 2

theorem cutoffM_le_positive_sq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    cutoffM a x ≤ max x 0 ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    unfold cutoffM
    nlinarith only [sq_nonneg (x - cutoffH a x)]
  · have hz : cutoffRoot a x = 0 :=
      cutoffRoot_zero ha (le_trans (le_of_not_ge hx) (by positivity))
    simp only [cutoffM, cutoffH, hz, zero_pow (by decide : 2 ≠ 0), mul_zero,
      sub_self, max_eq_right (le_of_not_ge hx), le_refl]

theorem cutoffM_eq_sq {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    cutoffM a x = x ^ 2 := by
  rw [cutoffM, cutoffH, cutoffRoot_sq ha hx]
  ring

theorem cutoffM_strict_iff {a x D : ℝ} (ha : 0 < a) (hD : a ≤ D) :
    D ^ 2 < cutoffM a x ↔ D < x := by
  have hDpos : 0 < D := ha.trans_le hD
  constructor
  · intro hm
    have hle := cutoffM_le_positive_sq ha x
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx] at hle
      nlinarith only [hm, hle, hx, hDpos]
    · rw [max_eq_right (le_of_not_ge hx)] at hle
      nlinarith only [hm, hle, sq_nonneg D]
  · intro hx
    rw [cutoffM_eq_sq ha (hD.trans hx.le)]
    nlinarith only [hx, hDpos]

def centralCutoff (u : ℝ) : ℝ := 1 - Real.smoothTransition (4 * u - 1)

theorem centralCutoff_nonneg (u : ℝ) : 0 ≤ centralCutoff u :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem centralCutoff_le_one (u : ℝ) : centralCutoff u ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem centralCutoff_eq_one {u : ℝ} (hu : u ≤ 1 / 4) :
    centralCutoff u = 1 := by
  rw [centralCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem centralCutoff_eq_zero {u : ℝ} (hu : 1 / 2 ≤ u) :
    centralCutoff u = 0 := by
  rw [centralCutoff, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem centralCutoff_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) centralCutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

end HighDimensionalNeumannPolya.FrozenTrial
