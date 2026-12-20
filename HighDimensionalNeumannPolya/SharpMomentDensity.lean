module

public import HighDimensionalNeumannPolya.CappedMoment
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The one-dimensional integration weight for the final moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

def momentDensity (q T t : ℝ) :=
  if 0 ≤ t then 2 * t * deriv (cappedMoment q T) (t^2) else 0

variable {q T t : ℝ}

theorem momentDensity_nonneg (hq : 0 < q) (h : q ≤ T) (t : ℝ) :
    0 ≤ momentDensity q T t := by
  unfold momentDensity
  split
  · exact mul_nonneg (by positivity) (deriv_cappedMoment_mem hq h _).1
  · exact le_rfl

theorem momentDensity_le (hq : 0 < q) (h : q ≤ T) (ht : 0 ≤ t) :
    momentDensity q T t ≤ 2*t := by
  rw [momentDensity, ite_eq_left ht]
  exact mul_le_of_le_one_right (by positivity) (deriv_cappedMoment_mem hq h _).2

theorem support_momentDensity (hq : 0 < q) (h : q ≤ T) :
    Function.support (momentDensity q T) ⊆ Icc q (2*T) := by
  intro t ht
  by_cases ht₀ : 0 ≤ t
  · have hd : t^2 ∈ Function.support (deriv (cappedMoment q T)) := by
      intro he
      exact ht (by rw [momentDensity, ite_eq_left ht₀, he, mul_zero])
    have hh := support_deriv_cappedMoment hq h hd
    exact ⟨le_of_sq_le_sq (by nlinarith [hh.1]) ht₀, le_of_sq_le_sq
      (by nlinarith [hh.2]) (mul_nonneg (by norm_num) (hq.le.trans h))⟩
  · exact False.elim (ht (ite_eq_right ht₀))

theorem hasCompactSupport_momentDensity (hq : 0 < q) (h : q ≤ T) :
    HasCompactSupport (momentDensity q T) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_momentDensity hq h)

theorem momentDensity_smooth (hq : 0 < q) (h : q ≤ T) :
    ContDiff ℝ ∞ (momentDensity q T) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x < q
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with y hy
    by_contra he
    exact hy.not_ge (support_momentDensity hq h he).1
  · have hd := (contDiff_infty_iff_deriv.mp (cappedMoment_smooth q T)).2
    have hc : ContDiff ℝ ∞ (fun t : ℝ => 2*t*deriv (cappedMoment q T) (t^2)) :=
      (contDiff_const.mul contDiff_id).mul (hd.comp (contDiff_id.pow 2))
    apply (hc.contDiffAt (x := x)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (hq.trans_le (not_lt.mp hx))] with y hy
    exact ite_eq_left hy.le

theorem integral_momentDensity (hq : 0 < q) (h : q ≤ T) (ht : 0 ≤ t) :
    (∫ x in (0:ℝ)..t, momentDensity q T x) = cappedMoment q T (t^2) := by
  have hd := (contDiff_infty_iff_deriv.mp (cappedMoment_smooth q T)).1
  have hd' : ∀ x ∈ uIcc 0 t, HasDerivAt (fun r : ℝ => cappedMoment q T (r^2))
      (momentDensity q T x) x := by
    intro x hx
    rw [uIcc_of_le ht] at hx
    rw [momentDensity, ite_eq_left hx.1, mul_comm]
    simpa [Function.comp_def, Pi.pow_apply] using (hd (x^2)).hasDerivAt.comp x ((hasDerivAt_id' x).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
    ((momentDensity_smooth hq h).continuous.intervalIntegrable _ _)]
  simp [cappedMoment, truncatedMoment_at_zero]

def momentMass (q T : ℝ) := ∫ x in Ioi (0 : ℝ), momentDensity q T x * Real.exp (-x)

theorem momentMass_mem (hq : 0 < q) (h : q ≤ T) :
    momentMass q T ∈ Icc (0 : ℝ) 2 := by
  have hH := hasCompactSupport_momentDensity hq h
  have hc : Continuous (fun x => momentDensity q T x * Real.exp (-x)) :=
    (momentDensity_smooth hq h).continuous.mul (by fun_prop)
  have hi : Integrable (fun x => momentDensity q T x * Real.exp (-x)) := hc.integrable_of_hasCompactSupport hH.mul_right
  have hG := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1+1)
  have he := Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1+1)
  simp only [add_sub_cancel_right, Real.rpow_one, Real.Gamma_add_one one_ne_zero,
    Real.Gamma_one, mul_one] at hG he
  unfold momentMass
  refine ⟨setIntegral_nonneg measurableSet_Ioi
    (fun x _ => mul_nonneg (momentDensity_nonneg hq h _) (Real.exp_pos _).le), ?_⟩
  calc
    _ ≤ ∫ x in Ioi (0 : ℝ), 2 * (Real.exp (-x) * x) := by
      refine setIntegral_mono_on hi.integrableOn (hG.const_mul 2) measurableSet_Ioi ?_
      intro x hx
      rw [mul_left_comm, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right (momentDensity_le hq h (le_of_lt hx)) (Real.exp_pos _).le
    _ = 2 := by rw [integral_const_mul, ← he, mul_one]

end HighDimensionalNeumannPolya
