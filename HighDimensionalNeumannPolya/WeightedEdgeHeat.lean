module

public import HighDimensionalNeumannPolya.EdgeSizeIntegration
public import HighDimensionalNeumannPolya.EdgeHeatIntegration
public import HighDimensionalNeumannPolya.SpectrumTail

/-!
Weighted two-endpoint shell differences integrated against the genuine
indicator Fourier spectrum. This is the scalar integral underlying
the manuscript's weighted Hilbert--Schmidt commutator estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def weightedEdgeIntegral (f : ℝ → ℝ) (N : ℕ) (t : ℝ) (v : Point d) : ℝ :=
  (∫ ξ : Point d, weightedEdgeDifference f N t v ξ) / weyl d 1 ((d : ℝ) / 2)

theorem measurable_weightedEdgeIntegral {f : ℝ → ℝ} (hf : Measurable f)
    (N : ℕ) (t : ℝ) : Measurable (weightedEdgeIntegral (d := d) f N t) := by
  have hm : Measurable (fun z : Point d × Point d =>
      weightedEdgeDifference f N t z.1 z.2) := by
    unfold weightedEdgeDifference
    have h₁ : Continuous (fun z : Point d × Point d => shellX d t z.2) :=
      (continuous_shellX d t).comp continuous_snd
    have h₂ : Continuous (fun z : Point d × Point d => shellX d t (z.2 + z.1)) :=
      (continuous_shellX d t).comp (continuous_snd.add continuous_fst)
    exact (((measurable_const.add (h₁.measurable.max measurable_const)).add
      (h₂.measurable.max measurable_const)).pow_const (2 * N)).mul
      (((hf.comp h₁.measurable).sub (hf.comp h₂.measurable)).pow_const 2)
  exact (hm.stronglyMeasurable.integral_prod_right').measurable.div_const _

theorem weightedEdgeIntegral_nonneg (f : ℝ → ℝ) (N : ℕ) (t : ℝ) (v : Point d) :
    0 ≤ weightedEdgeIntegral f N t v :=
  div_nonneg (integral_nonneg fun ξ => weightedEdgeDifference_nonneg f N t v ξ)
    (by
      unfold weyl
      exact mul_nonneg (mul_nonneg (omega_pos d).le (by norm_num))
        (Real.rpow_nonneg (by positivity) _))

theorem integrable_weightedEdgeIntegral (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    Integrable (weightedEdgeIntegral f N t) (indicatorSpectrum Ω hfinite) := by
  let := indicatorSpectrum_isProbability Ω hfinite hpos
  apply (integrable_const
    (edgeSizeConstant C N * (8 * polynomialExpConstant (2 * N + 2 * M + 1) *
      Real.exp t))).mono'
  · exact (measurable_weightedEdgeIntegral hf N t).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (weightedEdgeIntegral_nonneg f N t v)]
      exact normalized_weightedEdgeDifference_size_le h hf hd ht N v

def smallWeightedEdgeIntegral (f : ℝ → ℝ) (N : ℕ) (t q : ℝ) : Point d → ℝ :=
  {v | 0 < momentumLength v ∧ momentumLength v ≤ q}.indicator (weightedEdgeIntegral f N t)

def tailWeightedEdgeIntegral (f : ℝ → ℝ) (N : ℕ) (t q : ℝ) : Point d → ℝ :=
  {v | q < momentumLength v}.indicator (weightedEdgeIntegral f N t)

theorem smallWeightedEdgeIntegral_le {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t q : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hq1 : q ≤ 1) (N : ℕ) (v : Point d) :
    smallWeightedEdgeIntegral f N t q v ≤
      (edgeWeightConstant C N * (220 * polynomialExpConstant (2 * N + 2 * M) *
        Real.exp t)) * logDisplacementProfile q v := by
  by_cases hv : 0 < momentumLength v ∧ momentumLength v ≤ q
  · rw [smallWeightedEdgeIntegral, indicator_of_mem hv,
      logDisplacementProfile, indicator_of_mem hv]
    exact (normalized_weightedEdgeDifference_le h hf hd ht ht1 N hv.1
      (hv.2.trans hq1)).trans_eq (by ring)
  · rw [smallWeightedEdgeIntegral, indicator_of_notMem hv,
      logDisplacementProfile, indicator_of_notMem hv, mul_zero]

theorem integrable_smallWeightedEdgeIntegral (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (q : ℝ) :
    Integrable (smallWeightedEdgeIntegral f N t q) (indicatorSpectrum Ω hfinite) := by
  apply (integrable_weightedEdgeIntegral Ω hfinite hpos h hf hd ht N).indicator
  exact ((isOpen_lt continuous_const continuous_momentumLength).measurableSet.inter
    (isClosed_le continuous_momentumLength continuous_const).measurableSet)

theorem integral_smallWeightedEdgeIntegral_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t q : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) (N : ℕ) :
    (∫ v, smallWeightedEdgeIntegral f N t q v ∂indicatorSpectrum Ω hfinite) ≤
      (edgeWeightConstant C N * (220 * polynomialExpConstant (2 * N + 2 * M) *
        Real.exp t)) *
      (36 * q * Real.log (2 / q) * normalizedHeatLoss Ω hfinite (1 / 4)) := by
  have hm := integral_mono (integrable_smallWeightedEdgeIntegral Ω hfinite hpos h hf hd ht N q)
    ((integrable_logDisplacementProfile Ω hfinite hpos hq hq1).const_mul
      (edgeWeightConstant C N * (220 * polynomialExpConstant (2 * N + 2 * M) * Real.exp t)))
    (smallWeightedEdgeIntegral_le h hf hd ht ht1 hq1 N)
  rw [integral_const_mul] at hm
  apply hm.trans
  apply mul_le_mul_of_nonneg_left (logDisplacementMoment_le Ω hfinite hpos hq hq1)
  exact mul_nonneg (edgeWeightConstant_nonneg C N)
    (mul_nonneg (mul_nonneg (by norm_num) (polynomialExpConstant_pos _).le) (Real.exp_pos _).le)

theorem tailWeightedEdgeIntegral_le {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (q : ℝ) (v : Point d) :
    tailWeightedEdgeIntegral f N t q v ≤
      (edgeSizeConstant C N * (8 * polynomialExpConstant (2 * N + 2 * M + 1) *
        Real.exp t)) * spectrumTailProfile q v := by
  by_cases hv : q < momentumLength v
  · rw [tailWeightedEdgeIntegral, indicator_of_mem hv,
      spectrumTailProfile, indicator_of_mem hv, mul_one]
    exact normalized_weightedEdgeDifference_size_le h hf hd ht N v
  · rw [tailWeightedEdgeIntegral, indicator_of_notMem hv,
      spectrumTailProfile, indicator_of_notMem hv, mul_zero]

theorem integrable_tailWeightedEdgeIntegral (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (q : ℝ) :
    Integrable (tailWeightedEdgeIntegral f N t q) (indicatorSpectrum Ω hfinite) := by
  apply (integrable_weightedEdgeIntegral Ω hfinite hpos h hf hd ht N).indicator
  exact (isOpen_lt continuous_const continuous_momentumLength).measurableSet

theorem integral_tailWeightedEdgeIntegral_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) (N : ℕ) :
    (∫ v, tailWeightedEdgeIntegral f N t q v ∂indicatorSpectrum Ω hfinite) ≤
      (edgeSizeConstant C N * (8 * polynomialExpConstant (2 * N + 2 * M + 1) *
        Real.exp t)) *
      (normalizedHeatLoss Ω hfinite (1 / 4) / tailHeatDeficit q) := by
  have hm := integral_mono (integrable_tailWeightedEdgeIntegral Ω hfinite hpos h hf hd ht N q)
    ((integrable_spectrumTailProfile Ω hfinite hpos q).const_mul
      (edgeSizeConstant C N * (8 * polynomialExpConstant (2 * N + 2 * M + 1) * Real.exp t)))
    (tailWeightedEdgeIntegral_le h hf hd ht N q)
  rw [integral_const_mul] at hm
  apply hm.trans
  apply mul_le_mul_of_nonneg_left (integral_spectrumTailProfile_le Ω hfinite hpos hq)
  exact mul_nonneg (edgeSizeConstant_nonneg C N)
    (mul_nonneg (mul_nonneg (by norm_num) (polynomialExpConstant_pos _).le) (Real.exp_pos _).le)

theorem momentumLength_eq_zero_iff (v : Point d) : momentumLength v = 0 ↔ v = 0 := by
  rw [momentumLength, mul_eq_zero, or_iff_right (by positivity : 2 * Real.pi ≠ 0),
    norm_eq_zero]

theorem weightedEdgeIntegral_zero (f : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    weightedEdgeIntegral (d := d) f N t 0 = 0 := by
  simp only [weightedEdgeIntegral, weightedEdgeDifference, add_zero, sub_self,
    zero_pow (by decide : 2 ≠ 0), mul_zero, integral_zero, zero_div]

theorem weightedEdgeIntegral_eq_split (f : ℝ → ℝ) (N : ℕ) (t q : ℝ) (v : Point d) :
    weightedEdgeIntegral f N t v =
      smallWeightedEdgeIntegral f N t q v + tailWeightedEdgeIntegral f N t q v := by
  by_cases hv : 0 < momentumLength v
  · by_cases hvq : momentumLength v ≤ q
    · rw [smallWeightedEdgeIntegral, tailWeightedEdgeIntegral, indicator_of_mem
        (show 0 < momentumLength v ∧ momentumLength v ≤ q from ⟨hv, hvq⟩),
        indicator_of_notMem (not_lt.mpr hvq), add_zero]
    · rw [smallWeightedEdgeIntegral, tailWeightedEdgeIntegral,
        indicator_of_notMem (show ¬ (0 < momentumLength v ∧ momentumLength v ≤ q) from
          fun h => hvq h.2), indicator_of_mem (lt_of_not_ge hvq), zero_add]
  · have hv0 : momentumLength v = 0 := le_antisymm (le_of_not_gt hv) (momentumLength_nonneg v)
    have hv' : v = 0 := (momentumLength_eq_zero_iff v).mp hv0
    rw [smallWeightedEdgeIntegral, tailWeightedEdgeIntegral,
      indicator_of_notMem (show ¬ (0 < momentumLength v ∧ momentumLength v ≤ q) from
        fun h => hv h.1)]
    by_cases hvq : q < momentumLength v
    · rw [indicator_of_mem hvq, zero_add]
    · rw [indicator_of_notMem hvq, add_zero, hv', weightedEdgeIntegral_zero]

theorem integral_weightedEdgeIntegral_relative_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t q : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) (N : ℕ) :
    (∫ v, weightedEdgeIntegral f N t v ∂indicatorSpectrum Ω hfinite) ≤
      (edgeWeightConstant C N * (220 * polynomialExpConstant (2 * N + 2 * M) *
        Real.exp t)) *
        (36 * q * Real.log (2 / q) * normalizedHeatLoss Ω hfinite (1 / 4)) +
      (edgeSizeConstant C N * (8 * polynomialExpConstant (2 * N + 2 * M + 1) *
        Real.exp t)) * (normalizedHeatLoss Ω hfinite (1 / 4) / tailHeatDeficit q) := by
  have heq : weightedEdgeIntegral (d := d) f N t =
      fun v => smallWeightedEdgeIntegral f N t q v + tailWeightedEdgeIntegral f N t q v :=
    funext (weightedEdgeIntegral_eq_split f N t q)
  rw [heq, integral_add
    (integrable_smallWeightedEdgeIntegral Ω hfinite hpos h hf hd ht N q)
    (integrable_tailWeightedEdgeIntegral Ω hfinite hpos h hf hd ht N q)]
  exact add_le_add
    (integral_smallWeightedEdgeIntegral_le Ω hfinite hpos h hf hd ht ht1 hq hq1 N)
    (integral_tailWeightedEdgeIntegral_le Ω hfinite hpos h hf hd ht hq N)

end HighDimensionalNeumannPolya
