module

public import HighDimensionalNeumannPolya.DisplacementGaussian
public import HighDimensionalNeumannPolya.WeightedKernelNormalization

/-!
Actual regularized two-endpoint position kernels with arbitrary joint
polynomial weights and even physical displacement powers. Their
double integrals equal the volume/Weyl-normalized scalar integrals,
and every positive displacement degree is bounded by the relative
heat mass, uniformly in the Euclidean open set.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem measurable_frozenPolynomialOverlap_joint (ε : ℝ≥0) (N : ℕ)
    (t : ℝ) (e : Point d) :
    Measurable (fun z : Point d × Point d => frozenPolynomialOverlap ε N t e z.1 z.2) := by
  have h₁ : Continuous (fun z : Point d × Point d =>
      frozenXSymbol ε ((d : ℝ) / 2) t z.2) :=
    (frozenXSymbol_continuous ε ((d : ℝ) / 2) t).comp continuous_snd
  have h₂ : Continuous (fun z : Point d × Point d =>
      frozenXSymbol ε ((d : ℝ) / 2) t (z.2 + z.1)) :=
    (frozenXSymbol_continuous ε ((d : ℝ) / 2) t).comp
    (continuous_snd.add continuous_fst)
  have hb₁ : Continuous (fun z : Point d × Point d => endpointPolynomialBase ε e z.2) :=
    (continuous_endpointPolynomialBase ε e).comp continuous_snd
  have hb₂ : Continuous (fun z : Point d × Point d => endpointPolynomialBase ε e (z.2 + z.1)) :=
    (continuous_endpointPolynomialBase ε e).comp (continuous_snd.add continuous_fst)
  exact ((hb₁.add hb₂).pow N).measurable.indicator
    ((measurableSet_le measurable_const h₁.measurable).inter
      (measurableSet_le measurable_const h₂.measurable))

def frozenOverlapIntegral (ε : ℝ≥0) (N n : ℕ) (t : ℝ)
    (e v : Point d) : ℝ :=
  momentumLength v ^ (2 * n) *
    ((∫ ξ : Point d, frozenPolynomialOverlap ε N t e v ξ) / weyl d 1 ((d : ℝ) / 2))

theorem measurable_frozenOverlapIntegral (ε : ℝ≥0) (N n : ℕ)
    (t : ℝ) (e : Point d) : Measurable (frozenOverlapIntegral ε N n t e) := by
  have hm := (measurable_frozenPolynomialOverlap_joint ε N t e).stronglyMeasurable.integral_prod_right'
    (ν := volume)
  exact (continuous_momentumLength.pow (2 * n)).measurable.mul (hm.measurable.div_const _)

theorem frozenOverlapIntegral_nonneg (ε : ℝ≥0) (N n : ℕ)
    (t : ℝ) (e v : Point d) : 0 ≤ frozenOverlapIntegral ε N n t e v := by
  apply mul_nonneg (pow_nonneg (momentumLength_nonneg v) _)
  apply div_nonneg (integral_nonneg (frozenPolynomialOverlap_nonneg ε N t e v))
  unfold weyl
  exact mul_nonneg (mul_nonneg (omega_pos d).le zero_le_one) (Real.rpow_nonneg (by positivity) _)

theorem frozenOverlapIntegral_le_gaussian (hd : 4 ≤ d) (ε : ℝ≥0) (N n : ℕ)
    {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) (e : Point d) (he : ‖e‖ = 1)
    (v : Point d) :
    frozenOverlapIntegral ε N n t e v ≤ frozenOverlapMassBound ε N T *
      (momentumLength v ^ (2 * n) *
        Real.exp (-(fullWeightExponent ε / 32) * momentumLength v ^ 2)) := by
  exact (mul_le_mul_of_nonneg_left
    (normalized_frozenPolynomialOverlap_le hd ε N ht hT hp e he v)
    (pow_nonneg (momentumLength_nonneg v) _)).trans_eq (by
      rw [show -fullWeightExponent ε * momentumLength v ^ 2 / 32 =
        -(fullWeightExponent ε / 32) * momentumLength v ^ 2 by ring]
      ring)

theorem frozenOverlapIntegral_le_constant (hd : 4 ≤ d) (ε : ℝ≥0) (N n : ℕ)
    {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) (e : Point d) (he : ‖e‖ = 1)
    (v : Point d) :
    frozenOverlapIntegral ε N n t e v ≤ frozenOverlapMassBound ε N T *
      displacementGaussianConstant (fullWeightExponent ε / 32) n :=
  (frozenOverlapIntegral_le_gaussian hd ε N n ht hT hp e he v).trans
    (mul_le_mul_of_nonneg_left (momentum_pow_scaledGaussian_le_constant
      (div_pos (fullWeightExponent_pos ε) (by norm_num)) n v) (frozenOverlapMassBound_nonneg ε N T))

theorem integrable_frozenOverlapIntegral (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0) (N n : ℕ)
    {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) (e : Point d) (he : ‖e‖ = 1) :
    Integrable (frozenOverlapIntegral ε N n t e) (indicatorSpectrum Ω hfinite) := by
  let := indicatorSpectrum_isProbability Ω hfinite hpos
  apply (integrable_const (frozenOverlapMassBound ε N T *
    displacementGaussianConstant (fullWeightExponent ε / 32) n)).mono'
  · exact (measurable_frozenOverlapIntegral ε N n t e).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (frozenOverlapIntegral_nonneg ε N n t e v)]
      exact frozenOverlapIntegral_le_constant hd ε N n ht hT hp e he v

theorem integral_frozenOverlapIntegral_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {n : ℕ} (hn : 1 ≤ n) {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) (e : Point d) (he : ‖e‖ = 1) :
    (∫ v : Point d, frozenOverlapIntegral ε N n t e v ∂indicatorSpectrum Ω hfinite) ≤
      frozenOverlapMassBound ε N T * displacementGaussianHeatConstant (fullWeightExponent ε / 32) n *
        normalizedHeatLoss Ω hfinite (1 / 4) := by
  have ha : 0 < fullWeightExponent ε / 32 := div_pos (fullWeightExponent_pos ε) (by norm_num)
  have hm := integral_mono (integrable_frozenOverlapIntegral Ω hfinite hpos hd ε N n ht hT hp e he)
    ((integrable_momentum_pow_scaledGaussian Ω hfinite hpos ha n).const_mul
      (frozenOverlapMassBound ε N T)) (frozenOverlapIntegral_le_gaussian hd ε N n ht hT hp e he)
  rw [integral_const_mul] at hm
  exact (hm.trans (mul_le_mul_of_nonneg_left
    (integral_momentum_pow_scaledGaussian_heat_le Ω hfinite hpos ha hn)
      (frozenOverlapMassBound_nonneg ε N T))).trans_eq (by ring)

def frozenPositionKernelSq (Ω : Opens (Point d)) (ε : ℝ≥0) (N n : ℕ)
    (t : ℝ) (e : Point d) : ℝ≥0∞ :=
  ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
    (frozenPolynomialOverlap ε N t e (η - ξ) ξ *
      momentumLength (η - ξ) ^ (2 * n) * ‖positionKernel Ω ξ η‖ ^ 2)

theorem frozenPositionKernelSq_eq_displacement (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (N n : ℕ)
    (t : ℝ) (e : Point d) :
    frozenPositionKernelSq Ω ε N n t e =
      ∫⁻ v : Point d, ∫⁻ ξ : Point d, ENNReal.ofReal
        (frozenPolynomialOverlap ε N t e v ξ * momentumLength v ^ (2 * n) *
          ‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
  unfold frozenPositionKernelSq
  have hshift (ξ : Point d) :
      (∫⁻ η : Point d, ENNReal.ofReal (frozenPolynomialOverlap ε N t e (η - ξ) ξ *
        momentumLength (η - ξ) ^ (2 * n) * ‖positionKernel Ω ξ η‖ ^ 2)) =
        ∫⁻ v : Point d, ENNReal.ofReal (frozenPolynomialOverlap ε N t e v ξ *
          momentumLength v ^ (2 * n) * ‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
    rw [← lintegral_add_left_eq_self (μ := volume) (fun η : Point d => ENNReal.ofReal
      (frozenPolynomialOverlap ε N t e (η - ξ) ξ * momentumLength (η - ξ) ^ (2 * n) *
        ‖positionKernel Ω ξ η‖ ^ 2)) ξ]
    apply lintegral_congr
    intro v
    rw [norm_positionKernel_swap Ω ξ (ξ + v)]
    simp only [positionKernel, add_sub_cancel_left]
  simp_rw [hshift]
  apply lintegral_lintegral_swap
  have hF : Continuous (𝓕 (positionIndicator Ω)) :=
    continuous_fourierIntegral (integrable_positionIndicator Ω hfinite)
  exact (ENNReal.measurable_ofReal.comp
    ((((measurable_frozenPolynomialOverlap_joint ε N t e).comp measurable_swap).mul
      ((continuous_momentumLength.pow (2 * n)).measurable.comp measurable_snd)).mul
        ((hF.measurable.comp measurable_snd).norm.pow_const 2))).aemeasurable

theorem frozenPositionKernelSq_eq_scalar (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0) (N n : ℕ)
    {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) (e : Point d) (he : ‖e‖ = 1) :
    frozenPositionKernelSq Ω ε N n t e =
      ENNReal.ofReal (domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
        (∫ v : Point d, frozenOverlapIntegral ε N n t e v ∂indicatorSpectrum Ω hfinite)) := by
  let W := weyl d 1 ((d : ℝ) / 2)
  have hW : 0 < W := weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hV := domainVolume_pos hpos hfinite
  have hp₀ : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp
    nlinarith only [hp, sq_nonneg (ε : ℝ)]
  rw [frozenPositionKernelSq_eq_displacement Ω hfinite ε N n t e]
  have hinner (v : Point d) :
      (∫⁻ ξ : Point d, ENNReal.ofReal (frozenPolynomialOverlap ε N t e v ξ *
        momentumLength v ^ (2 * n) * ‖𝓕 (positionIndicator Ω) v‖ ^ 2)) =
        ENNReal.ofReal W * ENNReal.ofReal (frozenOverlapIntegral ε N n t e v) *
          ENNReal.ofReal (‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
    simp_rw [ENNReal.ofReal_mul (mul_nonneg
      (frozenPolynomialOverlap_nonneg ε N t e v _) (pow_nonneg (momentumLength_nonneg v) _)),
      ENNReal.ofReal_mul (frozenPolynomialOverlap_nonneg ε N t e v _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_frozenPolynomialOverlap ε N t hp₀ e v)
        (Filter.Eventually.of_forall (frozenPolynomialOverlap_nonneg ε N t e v))]
    rw [← ENNReal.ofReal_mul (integral_nonneg (frozenPolynomialOverlap_nonneg ε N t e v)),
      ← ENNReal.ofReal_mul hW.le]
    congr 2
    unfold frozenOverlapIntegral
    change (∫ ξ, frozenPolynomialOverlap ε N t e v ξ) * momentumLength v ^ (2 * n) =
      W * (momentumLength v ^ (2 * n) * ((∫ ξ, frozenPolynomialOverlap ε N t e v ξ) / W))
    field_simp
  simp_rw [hinner]
  have hpoint : (fun v : Point d => ENNReal.ofReal W *
      ENNReal.ofReal (frozenOverlapIntegral ε N n t e v) *
        ENNReal.ofReal (‖𝓕 (positionIndicator Ω) v‖ ^ 2)) =ᵐ[volume]
      fun v => ENNReal.ofReal W * ENNReal.ofReal
        (frozenOverlapIntegral ε N n t e v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) := by
    filter_upwards [fourier_domainIndicator_positionIndicator Ω hfinite] with v hv
    rw [hv, ENNReal.ofReal_mul (frozenOverlapIntegral_nonneg ε N n t e v), mul_assoc]
  rw [lintegral_congr_ae hpoint, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hi : Integrable (fun v : Point d =>
      frozenOverlapIntegral ε N n t e v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) := by
    apply (integrable_norm_sq (𝓕 (domainIndicator Ω hfinite))).bdd_mul
      (measurable_frozenOverlapIntegral ε N n t e).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (frozenOverlapIntegral_nonneg ε N n t e v)]
      exact frozenOverlapIntegral_le_constant hd ε N n ht hT hp e he v
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun v => mul_nonneg (frozenOverlapIntegral_nonneg ε N n t e v)
      (sq_nonneg _))]
  rw [integral_indicatorSpectrum, ← ENNReal.ofReal_mul hW.le]
  congr 1
  field_simp
  dsimp only [W]
  ring

theorem frozenPositionKernelSq_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {n : ℕ} (hn : 1 ≤ n) {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) (e : Point d) (he : ‖e‖ = 1) :
    frozenPositionKernelSq Ω ε N n t e ≤ ENNReal.ofReal
      (frozenOverlapMassBound ε N T * displacementGaussianHeatConstant (fullWeightExponent ε / 32) n *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4)) := by
  rw [frozenPositionKernelSq_eq_scalar Ω hfinite hpos hd ε N n ht hT hp e he]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left
    (integral_frozenOverlapIntegral_heat_le Ω hfinite hpos hd ε N hn ht hT hp e he)
    (mul_nonneg (domainVolume_pos hpos hfinite).le
      (weyl_pos d (by norm_num : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < d / 2)).le)).trans_eq (by ring)

end HighDimensionalNeumannPolya
