module

public import HighDimensionalNeumannPolya.LogEdgeIntegral
public import HighDimensionalNeumannPolya.LogDisplacement
public import Mathlib.MeasureTheory.Integral.Prod

/-!
The logarithmic radial edge bound integrated against the genuine
normalized Fourier power measure of an indicator. This is the
small-displacement contribution to the weighted commutator estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal
open scoped Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem tendsto_edgeLogScale_zero :
    Filter.Tendsto (fun q : ℝ => q * Real.log (2 / q)) (𝓝[>] 0) (𝓝 0) := by
  have hid : Filter.Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hlog : Filter.Tendsto (fun q : ℝ => Real.log q * q) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h := (hid.mul_const (Real.log 2)).sub hlog
  simp only [zero_mul, sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  change 0 < q at hq
  rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hq.ne']
  ring

def radialEdgeDisplacement (p t : ℝ) (N : ℕ) (q : ℝ) (v : Point d) : ℝ :=
  {v : Point d | 0 < momentumLength v ∧ momentumLength v ≤ q}.indicator
    (fun v => ∫ x in Ioi (0 : ℝ),
      (1 + x) ^ N * radialDensity p t x * edgeMinimum (momentumLength v) x) v

theorem measurable_radialEdgeDisplacement {p : ℝ} (hp : 2 ≤ p)
    (t : ℝ) (N : ℕ) (q : ℝ) :
    Measurable (radialEdgeDisplacement (d := d) p t N q) := by
  have hm : Measurable (fun z : Point d × ℝ =>
      (1 + z.2) ^ N * radialDensity p t z.2 * edgeMinimum (momentumLength z.1) z.2) := by
    apply Measurable.mul
    · exact ((measurable_const.add measurable_snd).pow_const N).mul
        ((measurable_radialDensity (by linarith only [hp]) t).comp measurable_snd)
    · exact measurable_snd.min
        (((continuous_momentumLength.measurable.comp measurable_fst).pow_const 2).div measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))).measurable.indicator
      ((isOpen_lt continuous_const continuous_momentumLength).measurableSet.inter
        (isClosed_le continuous_momentumLength continuous_const).measurableSet)

theorem radialEdgeDisplacement_nonneg (p t : ℝ) (N : ℕ) (q : ℝ) (v : Point d)
    (hp : 0 < p) : 0 ≤ radialEdgeDisplacement p t N q v := by
  apply indicator_nonneg
  intro z _
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hx]) N)
    (radialDensity_nonneg hp x)) (edgeMinimum_nonneg hx.le _)

theorem radialEdgeDisplacement_le {p t q : ℝ} (hp : 2 ≤ p)
    (ht : 0 ≤ t) (hq1 : q ≤ 1) (N : ℕ) (v : Point d) :
    radialEdgeDisplacement p t N q v ≤
      (11 * polynomialExpConstant N * Real.exp t) * logDisplacementProfile q v := by
  by_cases hv : 0 < momentumLength v ∧ momentumLength v ≤ q
  · rw [radialEdgeDisplacement, indicator_of_mem hv,
      logDisplacementProfile, indicator_of_mem hv]
    exact (radial_edgeIntegral_le hp ht hv.1 (hv.2.trans hq1) N).trans_eq (by ring)
  · rw [radialEdgeDisplacement, indicator_of_notMem hv,
      logDisplacementProfile, indicator_of_notMem hv, mul_zero]

theorem integrable_radialEdgeDisplacement (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {p t q : ℝ}
    (hp : 2 ≤ p) (ht : 0 ≤ t) (hq : 0 < q) (hq1 : q ≤ 1) (N : ℕ) :
    Integrable (radialEdgeDisplacement p t N q) (indicatorSpectrum Ω hfinite) := by
  apply ((integrable_logDisplacementProfile Ω hfinite hpos hq hq1).const_mul
    (11 * polynomialExpConstant N * Real.exp t)).mono'
  · exact (measurable_radialEdgeDisplacement hp t N q).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (radialEdgeDisplacement_nonneg p t N q v (by linarith only [hp]))]
      exact radialEdgeDisplacement_le hp ht hq1 N v

theorem integral_radialEdgeDisplacement_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {p t q : ℝ}
    (hp : 2 ≤ p) (ht : 0 ≤ t) (hq : 0 < q) (hq1 : q ≤ 1) (N : ℕ) :
    (∫ v, radialEdgeDisplacement p t N q v ∂indicatorSpectrum Ω hfinite) ≤
      396 * polynomialExpConstant N * Real.exp t *
        q * Real.log (2 / q) * normalizedHeatLoss Ω hfinite (1 / 4) := by
  have h := integral_mono (integrable_radialEdgeDisplacement Ω hfinite hpos hp ht hq hq1 N)
    ((integrable_logDisplacementProfile Ω hfinite hpos hq hq1).const_mul
      (11 * polynomialExpConstant N * Real.exp t))
    (radialEdgeDisplacement_le hp ht hq1 N)
  rw [integral_const_mul] at h
  have hC : 0 ≤ 11 * polynomialExpConstant N * Real.exp t :=
    mul_nonneg (mul_nonneg (by norm_num) (polynomialExpConstant_pos N).le) (Real.exp_pos _).le
  exact (h.trans (mul_le_mul_of_nonneg_left
    (logDisplacementMoment_le Ω hfinite hpos hq hq1) hC)).trans_eq (by ring)

end HighDimensionalNeumannPolya
