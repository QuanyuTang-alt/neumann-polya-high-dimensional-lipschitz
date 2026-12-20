module

public import HighDimensionalNeumannPolya.MomentLaw
public import HighDimensionalNeumannPolya.IntervalStep
public import HighDimensionalNeumannPolya.ShiftedCappedMoment
public import HighDimensionalNeumannPolya.RescaledSmoothFourierBounds

/-! Layer cake in the two variables of Section 15. Both strict inequalities
are retained pointwise. Neither integral assumes positivity of the
spectral argument. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {q T a b l h t : ℝ}

theorem layer_strict_iff (hl : 0 < l) (hh : 0 ≤ h) (ht : 0 < t) (y : ℝ) :
    l < y / (t+h)^2 ↔ t < Real.sqrt (y/l) - h := by
  rw [lt_sub_iff_add_lt, Real.lt_sqrt (by positivity), lt_div_iff₀ hl,
    lt_div_iff₀ (by positivity), mul_comm]

theorem moment_layer (hq : 0 < q) (hT : q ≤ T) (ha : 0 < a) (hab : a < b)
    (hh : 0 ≤ h) (y : ℝ) :
    (∫ t, rescaledRealTest (intervalStep a b) (t+h) y ∂momentLaw q T) =
      ∫ l, shiftedMoment q T l h y ∂intervalLaw a b := by
  have := momentLaw_finite hq hT
  have := intervalLaw_probability hab
  let F := fun t l : ℝ => if l < y/(t+h)^2 then (1:ℝ) else 0
  have hm : Measurable (Function.uncurry F) :=
    measurable_const.ite (measurableSet_lt measurable_snd (by fun_prop)) measurable_const
  have hi : Integrable (Function.uncurry F) ((momentLaw q T).prod (intervalLaw a b)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        simp only [Function.uncurry, F]; split <;> norm_num)
  calc
    _ = ∫ t, ∫ l, F t l ∂intervalLaw a b ∂momentLaw q T := by
      simp_rw [F, intervalLaw_strict hab]
      rfl
    _ = ∫ l, ∫ t, F t l ∂momentLaw q T ∂intervalLaw a b := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [intervalLaw_supported hab] with l hl
      rw [shiftedMoment, shiftedRootTest, ← momentLaw_strict hq hT]
      apply integral_congr_ae
      filter_upwards [momentLaw_supported hq hT] with t ht
      simp only [F, layer_strict_iff (ha.trans_le hl.1) hh (hq.trans_le ht.1)]

theorem momentPrimitive_bound (hq : 0 < q) (hT : q ≤ T) (x : ℝ) :
    |momentPrimitive q T x| ≤ (momentLaw q T).real univ := by
  have := momentLaw_finite hq hT
  rw [← momentLaw_strict hq hT, ← Real.norm_eq_abs, ← setIntegral_univ]
  simpa only [one_mul, mul_one] using norm_setIntegral_le_of_norm_le_const
    (f := fun t => if t < x then (1:ℝ) else 0) (C := (1:ℝ))
    (measure_lt_top (momentLaw q T) univ) (fun t _ => by split <;> norm_num)

theorem measurable_momentPrimitive (hq : 0 < q) (hT : q ≤ T) :
    Measurable (momentPrimitive q T) := (momentPrimitive_smooth hq hT).continuous.measurable

theorem TraceDistribution.integrated_layer (D : TraceDistribution) (hq : 0 < q)
    (hT : q ≤ T) (ha : 0 < a) (hab : a < b) (hh : 0 ≤ h) :
    Integrable (fun l => D.eval (shiftedMoment q T l h)) (intervalLaw a b) ∧
    (∫ t, D.eval (rescaledRealTest (intervalStep a b) (t+h)) ∂momentLaw q T) =
      ∫ l, D.eval (shiftedMoment q T l h) ∂intervalLaw a b := by
  have := momentLaw_finite hq hT
  have := intervalLaw_probability hab
  have hm : Measurable (Function.uncurry (fun t =>
      rescaledRealTest (intervalStep a b) (t+h))) :=
    (intervalStep_smooth a b).continuous.measurable.comp
      (show Measurable (fun z : ℝ × ℝ => z.2/(z.1+h)^2) by fun_prop)
  have hf := D.eval_integral (ν := momentLaw q T) hm (fun _ _ => intervalStep_abs_le _ _ _)
  have hm' : Measurable (Function.uncurry (fun l => shiftedMoment q T l h)) :=
    (measurable_momentPrimitive hq hT).comp
      (show Measurable (fun z : ℝ × ℝ => Real.sqrt (z.2/z.1) - h) by fun_prop)
  have hg := D.eval_integral (ν := intervalLaw a b) hm'
    (fun _ _ => momentPrimitive_bound hq hT _)
  refine ⟨hg.1, hf.2.trans (Eq.trans ?_ hg.2.symm)⟩
  exact congrArg D.eval (funext (moment_layer hq hT ha hab hh))

end HighDimensionalNeumannPolya
