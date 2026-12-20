module

public import HighDimensionalNeumannPolya.SharpMomentDensity

/-! Integration of the weight on the whole real axis. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

def momentPrimitive (q T x : ℝ) := ∫ t in (0:ℝ)..x, momentDensity q T t

variable {q T x : ℝ}

theorem momentPrimitive_hasDerivAt (hq : 0 < q) (h : q ≤ T) (x : ℝ) :
    HasDerivAt (momentPrimitive q T) (momentDensity q T x) x := by
  have hc := (momentDensity_smooth hq h).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem momentPrimitive_smooth (hq : 0 < q) (h : q ≤ T) :
    ContDiff ℝ ∞ (momentPrimitive q T) := by
  rw [contDiff_infty_iff_deriv, show deriv (momentPrimitive q T) = momentDensity q T from
    funext fun x => (momentPrimitive_hasDerivAt hq h x).deriv]
  exact ⟨fun x => (momentPrimitive_hasDerivAt hq h x).differentiableAt,
    momentDensity_smooth hq h⟩

theorem momentPrimitive_zero (hq : 0 < q) (h : q ≤ T) (hx : x < q) :
    momentPrimitive q T x = 0 := by
  unfold momentPrimitive
  have he : ∀ y ∈ uIcc 0 x, momentDensity q T y = (0 : ℝ) := by
    intro y hy
    by_contra hn
    exact (not_le_of_gt (hy.2.trans_lt (max_lt hq hx))) (support_momentDensity hq h hn).1
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) he,
    intervalIntegral.integral_zero]

theorem momentPrimitive_sqrt (hq : 0 < q) (h : q ≤ T) (x : ℝ) :
    momentPrimitive q T (Real.sqrt x) = cappedMoment q T x := by
  rw [momentPrimitive, integral_momentDensity hq h (Real.sqrt_nonneg _), Real.sq_sqrt']
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left hx]
  · rw [max_eq_right hx, cappedMoment, cappedMoment, truncatedMoment_at_zero,
      truncatedMoment_at_zero, truncatedMoment_zero hq (hx.trans (by positivity)),
      truncatedMoment_zero (hq.trans_le h) (hx.trans (by positivity))]

end HighDimensionalNeumannPolya
