module

public import HighDimensionalNeumannPolya.MarkedPolynomialOverlap
public import HighDimensionalNeumannPolya.SupportedKernelHeat

/-!
Translation and Tonelli turn a Gaussian displacement majorant for a
nonnegative overlap into a relative position-kernel estimate. Actual high
endpoint marks preserve their exponential factor through this conversion.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def displacementWeightedPositionKernelSq (Ω : Opens (Point d))
    (w : Point d → Point d → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
    (w (η - ξ) ξ * momentumLength (η - ξ) ^ (2 * n) * ‖positionKernel Ω ξ η‖ ^ 2)

theorem displacementWeightedPositionKernelSq_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {w : Point d → Point d → ℝ} (hw : Measurable (Function.uncurry w)) (n : ℕ) :
    displacementWeightedPositionKernelSq Ω w n =
      ∫⁻ v : Point d, ∫⁻ ξ : Point d, ENNReal.ofReal
        (w v ξ * momentumLength v ^ (2 * n) * ‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
  unfold displacementWeightedPositionKernelSq
  have hshift (ξ : Point d) :
      (∫⁻ η : Point d, ENNReal.ofReal
        (w (η - ξ) ξ * momentumLength (η - ξ) ^ (2 * n) * ‖positionKernel Ω ξ η‖ ^ 2)) =
      ∫⁻ v : Point d, ENNReal.ofReal
        (w v ξ * momentumLength v ^ (2 * n) * ‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
    rw [← lintegral_add_left_eq_self (μ := volume) (fun η : Point d => ENNReal.ofReal
      (w (η - ξ) ξ * momentumLength (η - ξ) ^ (2 * n) * ‖positionKernel Ω ξ η‖ ^ 2)) ξ]
    apply lintegral_congr
    intro v
    rw [norm_positionKernel_swap Ω ξ (ξ + v)]
    simp only [positionKernel, add_sub_cancel_left]
  simp_rw [hshift]
  apply lintegral_lintegral_swap
  have hF := continuous_fourierIntegral (integrable_positionIndicator Ω hfinite)
  exact (ENNReal.measurable_ofReal.comp
    (((hw.comp measurable_swap).mul
      ((continuous_momentumLength.pow (2 * n)).measurable.comp measurable_snd)).mul
      ((hF.measurable.comp measurable_snd).norm.pow_const 2))).aemeasurable

theorem displacementWeightedPositionKernelSq_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 0 < d)
    {w : Point d → Point d → ℝ} (hw : Measurable (Function.uncurry w))
    (hwn : ∀ v ξ, 0 ≤ w v ξ) (hwi : ∀ v, Integrable (w v))
    {C k : ℝ} (hC : 0 ≤ C) (hk : 0 < k) {n : ℕ} (hn : 1 ≤ n)
    (hmass : ∀ v, (∫ ξ, w v ξ) / weyl d 1 ((d : ℝ) / 2) ≤
      C * Real.exp (-k * momentumLength v ^ 2)) :
    displacementWeightedPositionKernelSq Ω w n ≤ ENNReal.ofReal
      (C * displacementGaussianHeatConstant k n *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4)) := by
  let W := weyl d 1 ((d : ℝ) / 2)
  have hW : 0 < W := weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hV := domainVolume_pos hpos hfinite
  let g := fun v : Point d => momentumLength v ^ (2 * n) *
    Real.exp (-k * momentumLength v ^ 2)
  have hgn (v : Point d) : 0 ≤ g v :=
    mul_nonneg (pow_nonneg (momentumLength_nonneg v) _) (Real.exp_pos _).le
  have hgm : Measurable g :=
    (continuous_momentumLength.pow (2 * n)).measurable.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_momentumLength.pow 2))).measurable
  rw [displacementWeightedPositionKernelSq_eq Ω hfinite hw n]
  have hinner (v : Point d) :
      (∫⁻ ξ : Point d, ENNReal.ofReal
        (w v ξ * momentumLength v ^ (2 * n) * ‖𝓕 (positionIndicator Ω) v‖ ^ 2)) =
      ENNReal.ofReal ((∫ ξ, w v ξ) *
        momentumLength v ^ (2 * n) * ‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
    simp_rw [ENNReal.ofReal_mul (mul_nonneg (hwn v _) (pow_nonneg (momentumLength_nonneg v) _)),
      ENNReal.ofReal_mul (hwn v _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (hwi v) (Filter.Eventually.of_forall (hwn v)),
      ← ENNReal.ofReal_mul (integral_nonneg (hwn v)),
      ← ENNReal.ofReal_mul (mul_nonneg (integral_nonneg (hwn v))
        (pow_nonneg (momentumLength_nonneg v) _))]
  simp_rw [hinner]
  have hmass' (v : Point d) : (∫ ξ, w v ξ) ≤ W * (C * Real.exp (-k * momentumLength v ^ 2)) :=
    (div_le_iff₀ hW).mp (hmass v) |>.trans_eq (by ring)
  have hbound := lintegral_mono (μ := volume) fun v => ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right (hmass' v)
      (mul_nonneg (pow_nonneg (momentumLength_nonneg v) _) (sq_nonneg _))).trans_eq
      (show W * (C * Real.exp (-k * momentumLength v ^ 2)) *
        (momentumLength v ^ (2 * n) * ‖𝓕 (positionIndicator Ω) v‖ ^ 2) =
        W * C * (g v * ‖𝓕 (positionIndicator Ω) v‖ ^ 2) by dsimp only [g]; ring))
  have hpoint : (fun v : Point d =>
      ENNReal.ofReal (W * C * (g v * ‖𝓕 (positionIndicator Ω) v‖ ^ 2))) =ᵐ[volume]
      fun v => ENNReal.ofReal (W * C * (g v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2)) := by
    filter_upwards [fourier_domainIndicator_positionIndicator Ω hfinite] with v hv
    rw [hv]
  have hi : Integrable (fun v : Point d => g v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) := by
    apply (integrable_norm_sq (𝓕 (domainIndicator Ω hfinite))).bdd_mul hgm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgn v)]
      exact momentum_pow_scaledGaussian_le_constant hk n v
  have hrhs : (∫⁻ v : Point d, ENNReal.ofReal (W * C *
      (g v * ‖𝓕 (positionIndicator Ω) v‖ ^ 2))) =
      ENNReal.ofReal (W * C * domainVolume (Ω : Set (Point d)) *
        (∫ v, g v ∂indicatorSpectrum Ω hfinite)) := by
    rw [lintegral_congr_ae hpoint]
    simp_rw [ENNReal.ofReal_mul (mul_nonneg hW.le hC)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
        (fun v => mul_nonneg (hgn v) (sq_nonneg _))),
      ← ENNReal.ofReal_mul (mul_nonneg hW.le hC), integral_indicatorSpectrum]
    congr 1
    field_simp [hV.ne']
  have hbound' : (∫⁻ v : Point d, ENNReal.ofReal
      ((∫ ξ, w v ξ) * momentumLength v ^ (2 * n) * ‖𝓕 (positionIndicator Ω) v‖ ^ 2)) ≤
      ∫⁻ v : Point d, ENNReal.ofReal (W * C * (g v * ‖𝓕 (positionIndicator Ω) v‖ ^ 2) ) := by
    simpa only [mul_assoc] using hbound
  refine hbound'.trans ?_
  rw [hrhs]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left
    (integral_momentum_pow_scaledGaussian_heat_le Ω hfinite hpos hk hn)
    (mul_nonneg (mul_nonneg hW.le hC) (domainVolume_pos hpos hfinite).le)).trans_eq
      (by ring)

theorem measurable_markedPolynomialOverlap_joint {s : Set (Point d)}
    (hs : MeasurableSet s) (ε : ℝ≥0) (N : ℕ) (t : ℝ) (e : Point d) :
    Measurable (Function.uncurry (fun v => markedPolynomialOverlap s ε N t e v)) :=
  (measurable_frozenPolynomialOverlap_joint ε N t e).indicator
    (measurable_snd hs)

def highXPositionKernelSq (Ω : Opens (Point d)) (ε : ℝ≥0) (N n : ℕ)
    (t H : ℝ) (e : Point d) : ℝ≥0∞ :=
  displacementWeightedPositionKernelSq Ω (fun v => frozenHighXOverlap ε N t H e v) n

def highGPositionKernelSq (Ω : Opens (Point d)) (ε : ℝ≥0) (N n : ℕ)
    (t H : ℝ) (e : Point d) : ℝ≥0∞ :=
  displacementWeightedPositionKernelSq Ω (fun v => frozenHighGOverlap ε N t H e v) n

theorem highXPositionKernelSq_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {n : ℕ} (hn : 1 ≤ n) {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (H : ℝ) :
    highXPositionKernelSq Ω ε N n t H e ≤ ENNReal.ofReal
      (Real.exp (-fullWeightExponent ε * H / 4) * markedOverlapMassBound ε N T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 64) n *
          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4)) := by
  have hs : MeasurableSet {ξ : Point d | H ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ} :=
    measurableSet_le measurable_const (frozenXSymbol_continuous ε ((d : ℝ) / 2) t).measurable
  have hp₀ : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp
    nlinarith only [hp, sq_nonneg (ε : ℝ)]
  apply displacementWeightedPositionKernelSq_heat_le Ω hfinite hpos (by omega)
    (measurable_markedPolynomialOverlap_joint hs ε N t e)
    (markedPolynomialOverlap_nonneg _ ε N t e)
    (integrable_markedPolynomialOverlap hs ε N t hp₀ e)
    (mul_nonneg (Real.exp_pos _).le (markedOverlapMassBound_nonneg ε N T))
    (div_pos (fullWeightExponent_pos ε) (by norm_num)) hn
  intro v
  exact (normalized_frozenHighXOverlap_le hd ε N ht hT hp e he v H).trans_eq (by
    rw [show -fullWeightExponent ε * H / 4 -
      fullWeightExponent ε * momentumLength v ^ 2 / 64 =
      -fullWeightExponent ε * H / 4 +
        -(fullWeightExponent ε / 64) * momentumLength v ^ 2 by ring, Real.exp_add]
    ring)

theorem highGPositionKernelSq_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {n : ℕ} (hn : 1 ≤ n) {t T H : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (hH : 0 ≤ H)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    highGPositionKernelSq Ω ε N n t H e ≤ ENNReal.ofReal
      (Real.exp (-fullWeightExponent ε * H ^ 2 / 4) * markedOverlapMassBound ε N T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 64) n *
          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4)) := by
  have hs : MeasurableSet {ξ : Point d | H ≤ regularization ε ξ} :=
    measurableSet_le measurable_const (regularization_continuous ε).measurable
  have hp₀ : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp
    nlinarith only [hp, sq_nonneg (ε : ℝ)]
  apply displacementWeightedPositionKernelSq_heat_le Ω hfinite hpos (by omega)
    (measurable_markedPolynomialOverlap_joint hs ε N t e)
    (markedPolynomialOverlap_nonneg _ ε N t e)
    (integrable_markedPolynomialOverlap hs ε N t hp₀ e)
    (mul_nonneg (Real.exp_pos _).le (markedOverlapMassBound_nonneg ε N T))
    (div_pos (fullWeightExponent_pos ε) (by norm_num)) hn
  intro v
  exact (normalized_frozenHighGOverlap_le hd ε N ht hT hH hp e he v).trans_eq (by
    rw [show -fullWeightExponent ε * H ^ 2 / 4 -
      fullWeightExponent ε * momentumLength v ^ 2 / 64 =
      -fullWeightExponent ε * H ^ 2 / 4 +
        -(fullWeightExponent ε / 64) * momentumLength v ^ 2 by ring, Real.exp_add]
    ring)

end HighDimensionalNeumannPolya
