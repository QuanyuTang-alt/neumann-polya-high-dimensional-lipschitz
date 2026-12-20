module

public import HighDimensionalNeumannPolya.SourceLayerOverlap
public import HighDimensionalNeumannPolya.DisplacementGaussian
public import HighDimensionalNeumannPolya.WeightedKernelNormalization

/-!
The literal complex two-endpoint squared kernel is normalized using
translation and Tonelli. Gaussian overlap bounds imply the relative
heat-loss estimate for every positive even displacement degree.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceEndpointDisplacementMoment (f g : Point d → ℂ) (n : ℕ) (v : Point d) : ℝ :=
  momentumLength v ^ (2 * n) *
    ((∫ ξ : Point d, sourceEndpointOverlap f g v ξ) / weyl d 1 ((d : ℝ) / 2))

theorem measurable_sourceEndpointOverlap_joint {f g : Point d → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Measurable (fun z : Point d × Point d => sourceEndpointOverlap f g z.1 z.2) := by
  have hp : Continuous (physicalMomentum (d := d)) := by
    unfold physicalMomentum
    fun_prop
  exact ((((hf.comp hp).comp continuous_snd).norm.pow 2).mul
    (((hg.comp hp).comp (continuous_snd.add continuous_fst)).norm.pow 2)).measurable

theorem measurable_sourceEndpointDisplacementMoment {f g : Point d → ℂ}
    (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    Measurable (sourceEndpointDisplacementMoment f g n) := by
  have hm := (measurable_sourceEndpointOverlap_joint hf hg).stronglyMeasurable.integral_prod_right'
    (ν := volume)
  exact (continuous_momentumLength.pow (2 * n)).measurable.mul (hm.measurable.div_const _)

theorem sourceEndpointDisplacementMoment_nonneg (f g : Point d → ℂ)
    (n : ℕ) (v : Point d) :
    0 ≤ sourceEndpointDisplacementMoment f g n v := by
  apply mul_nonneg (pow_nonneg (momentumLength_nonneg v) _)
  apply div_nonneg (integral_nonneg (sourceEndpointOverlap_nonneg f g v))
  unfold weyl
  exact mul_nonneg (mul_nonneg (omega_pos d).le zero_le_one)
    (Real.rpow_nonneg (by positivity) _)

theorem sourceEndpointDisplacementMoment_le_gaussian {f g : Point d → ℂ}
    {a C : ℝ}
    (hm : ∀ v : Point d, (∫ ξ, sourceEndpointOverlap f g v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ C * Real.exp (-a * momentumLength v ^ 2))
    (n : ℕ) (v : Point d) :
    sourceEndpointDisplacementMoment f g n v ≤
      C * (momentumLength v ^ (2 * n) * Real.exp (-a * momentumLength v ^ 2)) :=
  (mul_le_mul_of_nonneg_left (hm v) (pow_nonneg (momentumLength_nonneg v) _)).trans_eq (by ring)

theorem integrable_sourceEndpointDisplacementMoment (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    {f g : Point d → ℂ} (hf : Continuous f) (hg : Continuous g)
    {a C : ℝ} (ha : 0 < a) (_hC : 0 ≤ C)
    (hm : ∀ v : Point d, (∫ ξ, sourceEndpointOverlap f g v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ C * Real.exp (-a * momentumLength v ^ 2)) (n : ℕ) :
    Integrable (sourceEndpointDisplacementMoment f g n) (indicatorSpectrum Ω hfinite) := by
  apply ((integrable_momentum_pow_scaledGaussian Ω hfinite hpos ha n).const_mul C).mono'
  · exact (measurable_sourceEndpointDisplacementMoment hf hg n).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sourceEndpointDisplacementMoment_nonneg f g n v)]
      exact sourceEndpointDisplacementMoment_le_gaussian hm n v

theorem integral_sourceEndpointDisplacementMoment_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    {f g : Point d → ℂ} (hf : Continuous f) (hg : Continuous g)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hm : ∀ v : Point d, (∫ ξ, sourceEndpointOverlap f g v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ C * Real.exp (-a * momentumLength v ^ 2))
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ v, sourceEndpointDisplacementMoment f g n v ∂indicatorSpectrum Ω hfinite) ≤
      C * displacementGaussianHeatConstant a n * normalizedHeatLoss Ω hfinite (1 / 4) := by
  have hi := integral_mono
    (integrable_sourceEndpointDisplacementMoment Ω hfinite hpos hf hg ha hC hm n)
    ((integrable_momentum_pow_scaledGaussian Ω hfinite hpos ha n).const_mul C)
    (sourceEndpointDisplacementMoment_le_gaussian hm n)
  rw [integral_const_mul] at hi
  exact (hi.trans (mul_le_mul_of_nonneg_left
    (integral_momentum_pow_scaledGaussian_heat_le Ω hfinite hpos ha hn) hC)).trans_eq (by ring)

def sourceEndpointPositionKernelSq (Ω : Opens (Point d)) (f g : Point d → ℂ)
    (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
    (‖f (physicalMomentum ξ)‖ ^ 2 * ‖g (physicalMomentum η)‖ ^ 2 *
      momentumLength (η - ξ) ^ (2 * n) * ‖positionKernel Ω ξ η‖ ^ 2)

theorem sourceEndpointPositionKernelSq_eq_displacement (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {f g : Point d → ℂ}
    (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    sourceEndpointPositionKernelSq Ω f g n =
      ∫⁻ v : Point d, ∫⁻ ξ : Point d, ENNReal.ofReal
        (sourceEndpointOverlap f g v ξ * momentumLength v ^ (2 * n) *
          ‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
  unfold sourceEndpointPositionKernelSq
  have hshift (ξ : Point d) :
      (∫⁻ η : Point d, ENNReal.ofReal
        (‖f (physicalMomentum ξ)‖ ^ 2 * ‖g (physicalMomentum η)‖ ^ 2 *
          momentumLength (η - ξ) ^ (2 * n) * ‖positionKernel Ω ξ η‖ ^ 2)) =
        ∫⁻ v : Point d, ENNReal.ofReal
          (sourceEndpointOverlap f g v ξ * momentumLength v ^ (2 * n) *
            ‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
    rw [← lintegral_add_left_eq_self (μ := volume) (fun η : Point d => ENNReal.ofReal
      (‖f (physicalMomentum ξ)‖ ^ 2 * ‖g (physicalMomentum η)‖ ^ 2 *
        momentumLength (η - ξ) ^ (2 * n) * ‖positionKernel Ω ξ η‖ ^ 2)) ξ]
    apply lintegral_congr
    intro v
    rw [norm_positionKernel_swap Ω ξ (ξ + v)]
    simp only [positionKernel, add_sub_cancel_left, sourceEndpointOverlap]
  simp_rw [hshift]
  apply lintegral_lintegral_swap
  have hF : Continuous (𝓕 (positionIndicator Ω)) :=
    continuous_fourierIntegral (integrable_positionIndicator Ω hfinite)
  exact (ENNReal.measurable_ofReal.comp
    ((((measurable_sourceEndpointOverlap_joint hf hg).comp measurable_swap).mul
      ((continuous_momentumLength.pow (2 * n)).measurable.comp measurable_snd)).mul
        ((hF.measurable.comp measurable_snd).norm.pow_const 2))).aemeasurable

theorem sourceEndpointPositionKernelSq_eq_scalar (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {f g : Point d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hi : ∀ v : Point d, Integrable (sourceEndpointOverlap f g v))
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hm : ∀ v : Point d, (∫ ξ, sourceEndpointOverlap f g v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ C * Real.exp (-a * momentumLength v ^ 2)) (n : ℕ) :
    sourceEndpointPositionKernelSq Ω f g n =
      ENNReal.ofReal (domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
        (∫ v, sourceEndpointDisplacementMoment f g n v ∂indicatorSpectrum Ω hfinite)) := by
  let W := weyl d 1 ((d : ℝ) / 2)
  have hW : 0 < W := weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hV := domainVolume_pos hpos hfinite
  rw [sourceEndpointPositionKernelSq_eq_displacement Ω hfinite hf hg n]
  have hinner (v : Point d) :
      (∫⁻ ξ : Point d, ENNReal.ofReal (sourceEndpointOverlap f g v ξ *
        momentumLength v ^ (2 * n) * ‖𝓕 (positionIndicator Ω) v‖ ^ 2)) =
        ENNReal.ofReal W * ENNReal.ofReal (sourceEndpointDisplacementMoment f g n v) *
          ENNReal.ofReal (‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
    simp_rw [ENNReal.ofReal_mul (mul_nonneg
      (sourceEndpointOverlap_nonneg f g v _) (pow_nonneg (momentumLength_nonneg v) _)),
      ENNReal.ofReal_mul (sourceEndpointOverlap_nonneg f g v _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (hi v)
        (Filter.Eventually.of_forall (sourceEndpointOverlap_nonneg f g v))]
    rw [← ENNReal.ofReal_mul (integral_nonneg (sourceEndpointOverlap_nonneg f g v)),
      ← ENNReal.ofReal_mul hW.le]
    congr 2
    unfold sourceEndpointDisplacementMoment
    change (∫ ξ, sourceEndpointOverlap f g v ξ) * momentumLength v ^ (2 * n) =
      W * (momentumLength v ^ (2 * n) * ((∫ ξ, sourceEndpointOverlap f g v ξ) / W))
    field_simp
  simp_rw [hinner]
  have hpoint : (fun v : Point d => ENNReal.ofReal W *
      ENNReal.ofReal (sourceEndpointDisplacementMoment f g n v) *
        ENNReal.ofReal (‖𝓕 (positionIndicator Ω) v‖ ^ 2)) =ᵐ[volume]
      fun v => ENNReal.ofReal W * ENNReal.ofReal
        (sourceEndpointDisplacementMoment f g n v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) := by
    filter_upwards [fourier_domainIndicator_positionIndicator Ω hfinite] with v hv
    rw [hv, ENNReal.ofReal_mul (sourceEndpointDisplacementMoment_nonneg f g n v), mul_assoc]
  rw [lintegral_congr_ae hpoint, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hbound (v : Point d) : sourceEndpointDisplacementMoment f g n v ≤
      C * displacementGaussianConstant a n :=
    (sourceEndpointDisplacementMoment_le_gaussian hm n v).trans
      (mul_le_mul_of_nonneg_left (momentum_pow_scaledGaussian_le_constant ha n v) hC)
  have hi' : Integrable (fun v : Point d =>
      sourceEndpointDisplacementMoment f g n v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) := by
    apply (integrable_norm_sq (𝓕 (domainIndicator Ω hfinite))).bdd_mul
      (measurable_sourceEndpointDisplacementMoment hf hg n).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sourceEndpointDisplacementMoment_nonneg f g n v)]
      exact hbound v
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (Filter.Eventually.of_forall fun v => mul_nonneg
      (sourceEndpointDisplacementMoment_nonneg f g n v) (sq_nonneg _))]
  rw [integral_indicatorSpectrum, ← ENNReal.ofReal_mul hW.le]
  congr 1
  field_simp
  dsimp only [W]
  ring

theorem sourceEndpointPositionKernelSq_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {f g : Point d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hi : ∀ v : Point d, Integrable (sourceEndpointOverlap f g v))
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hm : ∀ v : Point d, (∫ ξ, sourceEndpointOverlap f g v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ C * Real.exp (-a * momentumLength v ^ 2))
    {n : ℕ} (hn : 1 ≤ n) :
    sourceEndpointPositionKernelSq Ω f g n ≤ ENNReal.ofReal
      (C * displacementGaussianHeatConstant a n * domainVolume (Ω : Set (Point d)) *
        weyl d 1 ((d : ℝ) / 2) * normalizedHeatLoss Ω hfinite (1 / 4)) := by
  rw [sourceEndpointPositionKernelSq_eq_scalar Ω hfinite hpos hd hf hg hi ha hC hm n]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left
    (integral_sourceEndpointDisplacementMoment_heat_le Ω hfinite hpos hf hg ha hC hm hn)
    (mul_nonneg (domainVolume_pos hpos hfinite).le
      (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le)).trans_eq (by ring)

end HighDimensionalNeumannPolya
