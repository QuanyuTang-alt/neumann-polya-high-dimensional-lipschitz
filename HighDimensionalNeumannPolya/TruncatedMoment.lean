module

public import HighDimensionalNeumannPolya.SmoothCutoffDerivatives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
A concrete test for Sections 14 and 15. In the paper's variable b
the distribution function on positive b is smoothTransition (b² - 2).
Its density is supported on [√2, √3] inside (1, 2).
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

open FrozenTrial

def momentSlope (q y : ℝ) : ℝ := Real.smoothTransition (y / q ^ 2 - 2)

def truncatedMoment (q y : ℝ) : ℝ := ∫ x in (0 : ℝ)..y, momentSlope q x

theorem momentSlope_smooth (q : ℝ) : ContDiff ℝ ∞ (momentSlope q) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const (q ^ 2)).sub contDiff_const)

theorem momentSlope_mono (q : ℝ) : Monotone (momentSlope q) :=
  fun _ _ h => Real.smoothTransition.monotone
    (sub_le_sub (div_le_div_of_nonneg_right h (sq_nonneg q)) le_rfl)

theorem momentSlope_nonneg (q y : ℝ) : 0 ≤ momentSlope q y :=
  Real.smoothTransition.nonneg _

theorem momentSlope_le (q y : ℝ) : momentSlope q y ≤ 1 :=
  Real.smoothTransition.le_one _

theorem momentSlope_zero {q y : ℝ} (hq : 0 < q) (hy : y ≤ 2 * q ^ 2) :
    momentSlope q y = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ (by positivity)).mpr hy))

theorem momentSlope_one {q y : ℝ} (hq : 0 < q) (hy : 3 * q ^ 2 ≤ y) :
    momentSlope q y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith only [(le_div_iff₀ (sq_pos_of_pos hq)).mpr hy]

theorem truncatedMoment_hasDerivAt (q x : ℝ) :
    HasDerivAt (truncatedMoment q) (momentSlope q x) x := by
  have hc := (momentSlope_smooth q).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem deriv_truncatedMoment (q : ℝ) : deriv (truncatedMoment q) = momentSlope q :=
  funext fun _ => (truncatedMoment_hasDerivAt q _).deriv

theorem truncatedMoment_smooth (q : ℝ) : ContDiff ℝ ∞ (truncatedMoment q) := by
  rw [contDiff_infty_iff_deriv, deriv_truncatedMoment]
  exact ⟨fun _ => (truncatedMoment_hasDerivAt q _).differentiableAt, momentSlope_smooth q⟩

theorem truncatedMoment_tangent (q a x : ℝ) :
    truncatedMoment q a + momentSlope q a * (x - a) ≤ truncatedMoment q x := by
  have hc := (momentSlope_smooth q).continuous
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a x) (μ := volume)
  unfold truncatedMoment
  rw [← he]
  apply add_le_add_right
  rw [mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
  rcases le_total a x with h|h
  · exact intervalIntegral.integral_mono_on h intervalIntegrable_const
      (hc.intervalIntegrable a x) (fun _ hy => momentSlope_mono q hy.1)
  · rw [intervalIntegral.integral_symm x a, intervalIntegral.integral_symm x a, neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on h (hc.intervalIntegrable x a)
      intervalIntegrable_const (fun _ hy => momentSlope_mono q hy.2)

theorem truncatedMoment_at_zero (q : ℝ) : truncatedMoment q 0 = 0 :=
  intervalIntegral.integral_same

theorem truncatedMoment_nonneg {q : ℝ} (hq : 0 < q) (x : ℝ) : 0 ≤ truncatedMoment q x := by
  have h := truncatedMoment_tangent q 0 x
  rwa [momentSlope_zero hq (by positivity), truncatedMoment_at_zero, zero_mul, zero_add] at h

theorem truncatedMoment_le {q x : ℝ} (hx : 0 ≤ x) : truncatedMoment q x ≤ x := by
  have h := truncatedMoment_tangent q x 0
  rw [truncatedMoment_at_zero, zero_sub, mul_neg] at h
  linarith only [h, mul_le_of_le_one_left hx (momentSlope_le q x)]

theorem truncatedMoment_zero {q x : ℝ} (hq : 0 < q) (hx : x ≤ 2 * q ^ 2) :
    truncatedMoment q x = 0 := by
  have h := truncatedMoment_tangent q x 0
  rw [truncatedMoment_at_zero, momentSlope_zero hq hx, zero_mul, add_zero] at h
  exact le_antisymm h (truncatedMoment_nonneg hq _)

theorem truncatedMoment_zero_nhds {q : ℝ} (hq : 0 < q) :
    ∀ᶠ x in 𝓝 0, truncatedMoment q x = 0 :=
  (eventually_lt_nhds (by positivity : 0 < 2 * q ^ 2)).mono fun x hx =>
    truncatedMoment_zero hq hx.le

theorem truncatedMoment_lower {q : ℝ} (hq : 0 < q) (x : ℝ) :
    x - 3 * q ^ 2 ≤ truncatedMoment q x := by
  have h := truncatedMoment_tangent q (3 * q ^ 2) x
  rw [momentSlope_one hq le_rfl, one_mul] at h
  exact le_trans (le_add_of_nonneg_left (truncatedMoment_nonneg hq _)) h

end HighDimensionalNeumannPolya
