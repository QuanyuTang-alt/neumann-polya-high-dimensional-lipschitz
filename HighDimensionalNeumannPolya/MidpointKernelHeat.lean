module

public import HighDimensionalNeumannPolya.MidpointHeat
public import HighDimensionalNeumannPolya.WeightedKernelNormalization

/-!
The genuine two-variable position-kernel integral with positive shell
support, polynomial endpoint weights and momentum powers. Translation
and the Fourier power measure turn it into a scalar midpoint integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def midpointIntegral (N n : ℕ) (t : ℝ) (v : Point d) : ℝ :=
  momentumLength v ^ (2 * n) *
    ((∫ ξ, shellOverlapProfile t N v ξ) / weyl d 1 ((d : ℝ) / 2))

def midpointConstant (N : ℕ) : ℝ :=
  4 * (2 : ℝ) ^ N * polynomialExpConstant N

theorem midpointConstant_pos (N : ℕ) : 0 < midpointConstant N := by
  unfold midpointConstant
  have h := polynomialExpConstant_pos N
  positivity

theorem measurable_shellOverlapProfile_joint (N : ℕ) (t : ℝ) :
    Measurable (fun z : Point d × Point d => shellOverlapProfile t N z.1 z.2) := by
  have h₁ : Continuous (fun z : Point d × Point d => shellX d t z.2) :=
    (continuous_shellX d t).comp continuous_snd
  have h₂ : Continuous (fun z : Point d × Point d => shellX d t (z.2 + z.1)) :=
    (continuous_shellX d t).comp (continuous_snd.add continuous_fst)
  exact (((continuous_const.add h₁).add h₂).pow N).measurable.indicator
    ((isOpen_lt continuous_const h₁).measurableSet.inter
      (isOpen_lt continuous_const h₂).measurableSet)

theorem measurable_midpointIntegral (N n : ℕ) (t : ℝ) :
    Measurable (midpointIntegral (d := d) N n t) := by
  have hm :=
    (measurable_shellOverlapProfile_joint (d := d) N t).stronglyMeasurable.integral_prod_right'
      (ν := volume)
  exact (continuous_momentumLength.pow (2 * n)).measurable.mul
    (hm.measurable.div_const _)

theorem midpointIntegral_nonneg (N n : ℕ) (t : ℝ) (v : Point d) :
    0 ≤ midpointIntegral N n t v := by
  apply mul_nonneg (pow_nonneg (momentumLength_nonneg v) _)
  apply div_nonneg (integral_nonneg (shellOverlapProfile_nonneg t N v))
  unfold weyl
  exact mul_nonneg (mul_nonneg (omega_pos d).le (by norm_num))
    (Real.rpow_nonneg (by positivity) _)

theorem midpointIntegral_le_gaussian (hd : 4 ≤ d) {t : ℝ} (ht : 0 ≤ t)
    (N n : ℕ) (v : Point d) :
    midpointIntegral N n t v ≤ midpointConstant N * Real.exp t *
      (momentumLength v ^ (2 * n) * Real.exp (-momentumLength v ^ 2 / 8)) := by
  exact (mul_le_mul_of_nonneg_left (normalized_shellOverlap_le hd ht N v)
    (pow_nonneg (momentumLength_nonneg v) _)).trans_eq (by
      unfold midpointConstant
      ring)

theorem midpointIntegral_le_constant (hd : 4 ≤ d) {t : ℝ} (ht : 0 ≤ t)
    (N n : ℕ) (v : Point d) :
    midpointIntegral N n t v ≤
      midpointConstant N * Real.exp t * midpointGaussianConstant n :=
  (midpointIntegral_le_gaussian hd ht N n v).trans
    (mul_le_mul_of_nonneg_left (momentum_pow_gaussian_le_constant n v)
      (mul_nonneg (midpointConstant_pos N).le (Real.exp_pos _).le))

theorem integrable_midpointIntegral (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (N n : ℕ) :
    Integrable (midpointIntegral N n t) (indicatorSpectrum Ω hfinite) := by
  let := indicatorSpectrum_isProbability Ω hfinite hpos
  apply (integrable_const
    (midpointConstant N * Real.exp t * midpointGaussianConstant n)).mono'
  · exact (measurable_midpointIntegral N n t).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (midpointIntegral_nonneg N n t v)]
      exact midpointIntegral_le_constant hd ht N n v

theorem integral_midpointIntegral_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ v, midpointIntegral N n t v ∂indicatorSpectrum Ω hfinite) ≤
      midpointConstant N * Real.exp 1 * midpointHeatConstant n *
        normalizedHeatLoss Ω hfinite (1 / 4) := by
  have hm := integral_mono (integrable_midpointIntegral Ω hfinite hpos hd ht N n)
    ((integrable_momentum_pow_gaussian Ω hfinite hpos n).const_mul
      (midpointConstant N * Real.exp t)) (midpointIntegral_le_gaussian hd ht N n)
  rw [integral_const_mul] at hm
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht1)
    (midpointConstant_pos N).le
  calc
    _ ≤ midpointConstant N * Real.exp t *
        (midpointHeatConstant n * normalizedHeatLoss Ω hfinite (1 / 4)) :=
      hm.trans (mul_le_mul_of_nonneg_left
        (integral_momentum_pow_gaussian_heat_le Ω hfinite hpos hn)
        (mul_nonneg (midpointConstant_pos N).le (Real.exp_pos _).le))
    _ ≤ midpointConstant N * Real.exp 1 *
        (midpointHeatConstant n * normalizedHeatLoss Ω hfinite (1 / 4)) :=
      mul_le_mul_of_nonneg_right he
        (mul_nonneg (midpointHeatConstant_pos n).le (normalizedHeatLoss_nonneg Ω hfinite _))
    _ = _ := by ring

def midpointPositionKernelSq (Ω : Opens (Point d)) (N n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
    (shellOverlapProfile t N (η - ξ) ξ *
      momentumLength (η - ξ) ^ (2 * n) * ‖positionKernel Ω ξ η‖ ^ 2)

theorem midpointPositionKernelSq_eq_displacement (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (N n : ℕ) (t : ℝ) :
    midpointPositionKernelSq Ω N n t =
      ∫⁻ v : Point d, ∫⁻ ξ : Point d, ENNReal.ofReal
        (shellOverlapProfile t N v ξ *
          momentumLength v ^ (2 * n) * ‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
  unfold midpointPositionKernelSq
  have hshift (ξ : Point d) :
      (∫⁻ η : Point d, ENNReal.ofReal (shellOverlapProfile t N (η - ξ) ξ *
        momentumLength (η - ξ) ^ (2 * n) * ‖positionKernel Ω ξ η‖ ^ 2)) =
        ∫⁻ v : Point d, ENNReal.ofReal (shellOverlapProfile t N v ξ *
          momentumLength v ^ (2 * n) * ‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
    rw [← lintegral_add_left_eq_self (μ := volume) (fun η : Point d => ENNReal.ofReal
      (shellOverlapProfile t N (η - ξ) ξ * momentumLength (η - ξ) ^ (2 * n) *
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
    ((((measurable_shellOverlapProfile_joint N t).comp measurable_swap).mul
      ((continuous_momentumLength.pow (2 * n)).measurable.comp measurable_snd)).mul
        ((hF.measurable.comp measurable_snd).norm.pow_const 2))).aemeasurable

theorem midpointPositionKernelSq_eq_scalar (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (N n : ℕ) :
    midpointPositionKernelSq Ω N n t =
      ENNReal.ofReal (domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
        (∫ v, midpointIntegral N n t v ∂indicatorSpectrum Ω hfinite)) := by
  let W := weyl d 1 ((d : ℝ) / 2)
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hW : 0 < W := weyl_pos d (by norm_num) hp
  have hV := domainVolume_pos hpos hfinite
  rw [midpointPositionKernelSq_eq_displacement Ω hfinite N n t]
  have hinner (v : Point d) :
      (∫⁻ ξ : Point d, ENNReal.ofReal (shellOverlapProfile t N v ξ *
        momentumLength v ^ (2 * n) * ‖𝓕 (positionIndicator Ω) v‖ ^ 2)) =
        ENNReal.ofReal W * ENNReal.ofReal (midpointIntegral N n t v) *
          ENNReal.ofReal (‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
    simp_rw [ENNReal.ofReal_mul (mul_nonneg
      (shellOverlapProfile_nonneg t N v _) (pow_nonneg (momentumLength_nonneg v) _)),
      ENNReal.ofReal_mul (shellOverlapProfile_nonneg t N v _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_shellOverlapProfile t N v)
        (Filter.Eventually.of_forall (shellOverlapProfile_nonneg t N v))]
    rw [← ENNReal.ofReal_mul (integral_nonneg (shellOverlapProfile_nonneg t N v)),
      ← ENNReal.ofReal_mul hW.le]
    congr 2
    unfold midpointIntegral
    change (∫ ξ, shellOverlapProfile t N v ξ) * momentumLength v ^ (2 * n) =
      W * (momentumLength v ^ (2 * n) * ((∫ ξ, shellOverlapProfile t N v ξ) / W))
    field_simp
  simp_rw [hinner]
  have hpoint : (fun v : Point d => ENNReal.ofReal W *
      ENNReal.ofReal (midpointIntegral N n t v) *
        ENNReal.ofReal (‖𝓕 (positionIndicator Ω) v‖ ^ 2)) =ᵐ[volume]
      fun v => ENNReal.ofReal W * ENNReal.ofReal
        (midpointIntegral N n t v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) := by
    filter_upwards [fourier_domainIndicator_positionIndicator Ω hfinite] with v hv
    rw [hv, ENNReal.ofReal_mul (midpointIntegral_nonneg N n t v), mul_assoc]
  rw [lintegral_congr_ae hpoint, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hi : Integrable (fun v : Point d =>
      midpointIntegral N n t v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) := by
    apply (integrable_norm_sq (𝓕 (domainIndicator Ω hfinite))).bdd_mul
      (measurable_midpointIntegral N n t).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (midpointIntegral_nonneg N n t v)]
      exact midpointIntegral_le_constant hd ht N n v
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun v => mul_nonneg (midpointIntegral_nonneg N n t v)
      (sq_nonneg _))]
  rw [integral_indicatorSpectrum, ← ENNReal.ofReal_mul hW.le]
  congr 1
  field_simp
  dsimp [W]
  ring

theorem midpointPositionKernelSq_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    midpointPositionKernelSq Ω N n t ≤ ENNReal.ofReal
      (midpointConstant N * Real.exp 1 * midpointHeatConstant n *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4)) := by
  rw [midpointPositionKernelSq_eq_scalar Ω hfinite hpos hd ht N n]
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left
    (integral_midpointIntegral_heat_le Ω hfinite hpos hd ht ht1 N hn)
    (mul_nonneg (domainVolume_pos hpos hfinite).le
      (weyl_pos d (by norm_num : (0 : ℝ) < 1) hp).le)).trans_eq (by ring)

end HighDimensionalNeumannPolya
