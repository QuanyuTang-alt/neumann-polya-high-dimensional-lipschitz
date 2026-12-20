module

public import HighDimensionalNeumannPolya.SmoothDensityLaw
public import HighDimensionalNeumannPolya.SharpMomentPrimitive

/-! The time integration measure without the exponential tilt. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

def momentLaw (q T : ℝ) := densityLaw (momentDensity q T)

variable {q T : ℝ}

theorem momentDensity_integrable (hq : 0 < q) (h : q ≤ T) :
    Integrable (momentDensity q T) :=
  (momentDensity_smooth hq h).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_momentDensity hq h)

theorem momentLaw_finite (hq : 0 < q) (h : q ≤ T) : IsFiniteMeasure (momentLaw q T) :=
  densityLaw_finite (momentDensity_integrable hq h) (momentDensity_nonneg hq h)

theorem momentLaw_supported (hq : 0 < q) (h : q ≤ T) :
    ∀ᵐ x ∂momentLaw q T, x ∈ Icc q (2*T) :=
  densityLaw_supported (momentDensity_smooth hq h).continuous.measurable
    (support_momentDensity hq h)

theorem momentLaw_strict (hq : 0 < q) (h : q ≤ T) (x : ℝ) :
    (∫ t, if t < x then (1 : ℝ) else 0 ∂momentLaw q T) = momentPrimitive q T x :=
  densityLaw_strict_cdf (momentDensity_integrable hq h)
    (momentDensity_smooth hq h).continuous.measurable (momentDensity_nonneg hq h)
    (momentPrimitive_hasDerivAt hq h)
    (tendsto_const_nhds.congr' ((eventually_lt_atBot q).mono fun _ hy =>
      (momentPrimitive_zero hq h hy).symm)) x

theorem momentLaw_exp_integrable (hq : 0 < q) (h : q ≤ T) :
    Integrable (fun t => Real.exp (-t)) (momentLaw q T) := by
  have := momentLaw_finite hq h
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [momentLaw_supported hq h] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hq.le.trans ht.1))

theorem momentLaw_exp (hq : 0 < q) (h : q ≤ T) :
    (∫ t, Real.exp (-t) ∂momentLaw q T) = momentMass q T := by
  rw [momentLaw, integral_densityLaw (momentDensity_smooth hq h).continuous.measurable
    (momentDensity_nonneg hq h), momentMass]
  symm
  refine setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall fun x hx => ?_)
  have hn : momentDensity q T x = 0 := by
    by_contra he
    exact hx (hq.trans_le (support_momentDensity hq h he).1)
  rw [hn, zero_mul]

end HighDimensionalNeumannPolya
