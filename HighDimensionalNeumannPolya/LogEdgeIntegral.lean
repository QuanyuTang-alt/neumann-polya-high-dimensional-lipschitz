module

public import HighDimensionalNeumannPolya.RadialMoments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
The logarithmic radial integral at the square-root edge. The constants
are explicit and independent of the dimension and of the domain.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

def edgeMinimum (r x : ℝ) : ℝ := min x (r ^ 2 / x)

theorem edgeMinimum_nonneg {x : ℝ} (hx : 0 ≤ x) (r : ℝ) :
    0 ≤ edgeMinimum r x :=
  le_min hx (div_nonneg (sq_nonneg r) hx)

theorem edgeMinimum_le_radius {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    edgeMinimum r x ≤ r := by
  by_cases hxr : x ≤ r
  · exact (min_le_left _ _).trans hxr
  · exact (min_le_right _ _).trans
      ((div_le_iff₀ hx).mpr (by nlinarith only [hr, le_of_not_ge hxr]))

theorem integrableOn_exp_edgeMinimum {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => Real.exp (-x / 4) * edgeMinimum r x) (Ioi 0) := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-x / 4)) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 4 : ℝ) < 0) 0).congr
    exact Filter.Eventually.of_forall fun x => by
      change Real.exp ((-1 / 4) * x) = Real.exp (-x / 4)
      congr 1
      ring
  apply (hi.mul_const r).mono'
  · exact (Real.measurable_exp.comp (measurable_neg.div_const 4)).mul
      (measurable_id.min (measurable_const.div measurable_id)) |>.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (edgeMinimum_nonneg hx.le r))]
    exact mul_le_mul_of_nonneg_left (edgeMinimum_le_radius hr hx) (Real.exp_pos _).le

theorem integral_exp_quarter_Ioi (s : ℝ) :
    (∫ x in Ioi s, Real.exp (-x / 4)) = 4 * Real.exp (-s / 4) := by
  have heq : (fun x : ℝ => Real.exp (-x / 4)) =
      (fun x => Real.exp ((-1 / 4) * x)) := by
    funext x
    congr 1
    ring
  rw [heq, integral_exp_mul_Ioi (by norm_num : (-1 / 4 : ℝ) < 0)]
  rw [show (-1 / 4 : ℝ) * s = -s / 4 by ring]
  ring

theorem integral_exp_edgeMinimum_near_le {r : ℝ} (hr : 0 < r) :
    (∫ x in (0 : ℝ)..r, Real.exp (-x / 4) * edgeMinimum r x) ≤ r ^ 2 / 2 := by
  have hi := (integrableOn_exp_edgeMinimum hr).mono_set
    (show Ioc (0 : ℝ) r ⊆ Ioi 0 from fun _ hx => hx.1)
  have hfi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr hi
  have h := intervalIntegral.integral_mono_on hr.le hfi
    (continuous_id.intervalIntegrable 0 r) (fun x hx => by
      have he : Real.exp (-x / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hx.1])
      calc
        _ ≤ Real.exp (-x / 4) * x :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
        _ ≤ x := mul_le_of_le_one_left hx.1 he)
  exact h.trans_eq (by
    change (∫ x : ℝ in 0..r, x) = r ^ 2 / 2
    rw [integral_id]
    ring)

theorem integral_exp_edgeMinimum_middle_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (∫ x in r..(1 : ℝ), Real.exp (-x / 4) * edgeMinimum r x) ≤
      r ^ 2 * Real.log (1 / r) := by
  have hi := (integrableOn_exp_edgeMinimum hr).mono_set
    (show Ioc r (1 : ℝ) ⊆ Ioi 0 from fun x hx => hr.trans hx.1)
  have hfi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr1).mpr hi
  have hgi : IntervalIntegrable (fun x : ℝ => r ^ 2 * (1 / x)) volume r 1 :=
    (ContinuousOn.div continuousOn_const continuousOn_id
      (fun x hx => (hr.trans_le ((uIcc_of_le hr1) ▸ hx).1).ne')).intervalIntegrable
      |>.const_mul (r ^ 2)
  have h := intervalIntegral.integral_mono_on hr1 hfi hgi (fun x hx => by
    have hx0 := hr.trans_le hx.1
    have he : Real.exp (-x / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hx0])
    calc
      _ ≤ Real.exp (-x / 4) * (r ^ 2 / x) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
      _ ≤ r ^ 2 / x := mul_le_of_le_one_left (div_nonneg (sq_nonneg _) hx0.le) he
      _ = r ^ 2 * (1 / x) := by ring)
  rw [intervalIntegral.integral_const_mul,
    integral_one_div_of_pos hr (by norm_num)] at h
  exact h

theorem integral_exp_edgeMinimum_far_le {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioi (1 : ℝ), Real.exp (-x / 4) * edgeMinimum r x) ≤ 4 * r ^ 2 := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-x / 4)) (Ioi 1) := by
    apply (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 4 : ℝ) < 0) 1).congr
    exact Filter.Eventually.of_forall fun x => by
      change Real.exp ((-1 / 4) * x) = Real.exp (-x / 4)
      congr 1
      ring
  have h := integral_mono_ae
    ((integrableOn_exp_edgeMinimum hr).mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1)))
    (hi.mul_const (r ^ 2)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 1 < x at hx
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (min_le_right _ _).trans
        ((div_le_iff₀ (by linarith only [hx] : 0 < x)).mpr
          (le_mul_of_one_le_right (sq_nonneg _) hx.le)))
  rw [integral_mul_const, integral_exp_quarter_Ioi] at h
  have he : Real.exp (-(1 : ℝ) / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  nlinarith only [h, he, sq_nonneg r]

theorem integral_exp_edgeMinimum_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x / 4) * edgeMinimum r x) ≤
      11 * r ^ 2 * Real.log (2 / r) := by
  have hi := integrableOn_exp_edgeMinimum hr
  have hir := hi.mono_set (Ioi_subset_Ioi hr.le)
  have hi1 := hi.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  rw [← intervalIntegral.integral_interval_add_Ioi hi hir,
    ← intervalIntegral.integral_interval_add_Ioi hir hi1]
  have hnear := integral_exp_edgeMinimum_near_le hr
  have hmiddle := integral_exp_edgeMinimum_middle_le hr hr1
  have hfar := integral_exp_edgeMinimum_far_le hr
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hbase : Real.log 2 ≤ Real.log (2 / r) := by
    apply Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    apply (le_div_iff₀ hr).mpr
    linarith only [hr1]
  have hm : Real.log (1 / r) ≤ Real.log (2 / r) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hr.le)
  have hmul := mul_le_mul_of_nonneg_left (hlog2.trans hbase) (sq_nonneg r)
  have hmul' := mul_le_mul_of_nonneg_left hm (sq_nonneg r)
  nlinarith only [hnear, hmiddle, hfar, hmul, hmul']

theorem integrableOn_polynomial_edgeMinimum (N : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ N * Real.exp (-x / 2) * edgeMinimum r x)
      (Ioi 0) := by
  apply ((integrableOn_exp_edgeMinimum hr).const_mul (polynomialExpConstant N)).mono'
  · exact (((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ N).measurable.mul
      (Real.measurable_exp.comp (measurable_neg.div_const 2))).mul
      (measurable_id.min (measurable_const.div measurable_id))).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hx]) N)
        (Real.exp_pos _).le) (edgeMinimum_nonneg hx.le r))]
    exact (mul_le_mul_of_nonneg_right (polynomial_exp_le N hx.le)
      (edgeMinimum_nonneg hx.le r)).trans_eq (by ring)

theorem polynomial_edgeIntegral_le (N : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (∫ x in Ioi (0 : ℝ), (1 + x) ^ N * Real.exp (-x / 2) * edgeMinimum r x) ≤
      11 * polynomialExpConstant N * r ^ 2 * Real.log (2 / r) := by
  calc
    _ ≤ ∫ x in Ioi (0 : ℝ),
        polynomialExpConstant N * (Real.exp (-x / 4) * edgeMinimum r x) :=
      integral_mono_ae (integrableOn_polynomial_edgeMinimum N hr)
        ((integrableOn_exp_edgeMinimum hr).const_mul _) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact (mul_le_mul_of_nonneg_right (polynomial_exp_le N hx.le)
            (edgeMinimum_nonneg hx.le r)).trans_eq (by ring))
    _ = polynomialExpConstant N *
        ∫ x in Ioi (0 : ℝ), Real.exp (-x / 4) * edgeMinimum r x := integral_const_mul _ _
    _ ≤ polynomialExpConstant N * (11 * r ^ 2 * Real.log (2 / r)) :=
      mul_le_mul_of_nonneg_left (integral_exp_edgeMinimum_le hr hr1)
        (polynomialExpConstant_pos N).le
    _ = _ := by ring

theorem integrableOn_radial_edgeMinimum {p t r : ℝ} (hp : 2 ≤ p)
    (ht : 0 ≤ t) (hr : 0 < r) (N : ℕ) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ N * radialDensity p t x * edgeMinimum r x)
      (Ioi 0) := by
  apply ((integrableOn_polynomial_edgeMinimum N hr).const_mul (Real.exp t)).mono'
  · exact (((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ N).measurable.mul
      (measurable_radialDensity (by linarith only [hp]) t)).mul
      (measurable_id.min (measurable_const.div measurable_id))).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    have hpoly : 0 ≤ (1 + x) ^ N := pow_nonneg (by linarith only [hx]) N
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg hpoly (radialDensity_nonneg (by linarith only [hp]) x))
        (edgeMinimum_nonneg hx.le r))]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (radialDensity_le_exp hp ht hx.le) hpoly)
      (edgeMinimum_nonneg hx.le r)).trans_eq (by ring)

theorem radial_edgeIntegral_le {p t r : ℝ} (hp : 2 ≤ p)
    (ht : 0 ≤ t) (hr : 0 < r) (hr1 : r ≤ 1) (N : ℕ) :
    (∫ x in Ioi (0 : ℝ), (1 + x) ^ N * radialDensity p t x * edgeMinimum r x) ≤
      11 * polynomialExpConstant N * Real.exp t * r ^ 2 * Real.log (2 / r) := by
  calc
    _ ≤ ∫ x in Ioi (0 : ℝ),
        Real.exp t * ((1 + x) ^ N * Real.exp (-x / 2) * edgeMinimum r x) :=
      integral_mono_ae (integrableOn_radial_edgeMinimum hp ht hr N)
        ((integrableOn_polynomial_edgeMinimum N hr).const_mul _) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          change 0 < x at hx
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (radialDensity_le_exp hp ht hx.le)
              (pow_nonneg (by linarith only [hx]) N))
            (edgeMinimum_nonneg hx.le r)).trans_eq (by ring))
    _ = Real.exp t * ∫ x in Ioi (0 : ℝ),
        (1 + x) ^ N * Real.exp (-x / 2) * edgeMinimum r x := integral_const_mul _ _
    _ ≤ Real.exp t * (11 * polynomialExpConstant N * r ^ 2 * Real.log (2 / r)) :=
      mul_le_mul_of_nonneg_left (polynomial_edgeIntegral_le N hr hr1) (Real.exp_pos _).le
    _ = _ := by ring

end HighDimensionalNeumannPolya
