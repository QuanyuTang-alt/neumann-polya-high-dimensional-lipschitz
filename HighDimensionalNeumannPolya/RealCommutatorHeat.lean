module

public import HighDimensionalNeumannPolya.SupportedRootHeat
public import HighDimensionalNeumannPolya.WeightedKernelNormalization

/-!
Exact normalization and heat integration for real momentum symbols.
This reusable calculus is applied to the literal source weights.
Hilbert--Schmidt square is the intrinsic operator quantity throughout.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def realSymbolDifference (f : Point d → ℝ) (v ξ : Point d) : ℝ :=
  (f ξ - f (ξ + v)) ^ 2

def realSymbolDifferenceIntegral (f : Point d → ℝ) (v : Point d) : ℝ :=
  (∫ ξ : Point d, realSymbolDifference f v ξ) / weyl d 1 ((d : ℝ) / 2)

theorem measurable_realSymbolDifferenceIntegral {f : Point d → ℝ} (hf : Continuous f) :
    Measurable (realSymbolDifferenceIntegral f) := by
  have hj : Continuous (fun z : Point d × Point d => realSymbolDifference f z.1 z.2) :=
    ((hf.comp continuous_snd).sub (hf.comp (continuous_snd.add continuous_fst))).pow 2
  exact hj.measurable.stronglyMeasurable.integral_prod_right'.measurable.div_const _

theorem realSymbolDifferenceIntegral_nonneg (f : Point d → ℝ) (v : Point d) :
    0 ≤ realSymbolDifferenceIntegral f v := by
  apply div_nonneg (integral_nonneg fun ξ => sq_nonneg _)
  unfold weyl
  exact mul_nonneg (mul_nonneg (omega_pos d).le zero_le_one) (Real.rpow_nonneg (by positivity) _)

theorem realSymbolDifference_le_size (f : Point d → ℝ) (v ξ : Point d) :
    realSymbolDifference f v ξ ≤ 2 * (f ξ ^ 2 + f (ξ + v) ^ 2) := by
  unfold realSymbolDifference
  nlinarith only [sq_nonneg (f ξ + f (ξ + v))]

theorem integrable_realSymbolDifference {f : Point d → ℝ} (hf : Continuous f)
    (hi : Integrable (fun ξ => f ξ ^ 2)) (v : Point d) :
    Integrable (realSymbolDifference f v) := by
  apply ((hi.add (hi.comp_add_right v)).const_mul (2 : ℝ)).mono'
  · exact ((hf.sub (hf.comp (continuous_id.add continuous_const))).pow 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact realSymbolDifference_le_size f v ξ

theorem realSymbolDifferenceIntegral_size_le (hd : 0 < d) {f : Point d → ℝ}
    (hf : Continuous f) (hi : Integrable (fun ξ => f ξ ^ 2)) (v : Point d) :
    realSymbolDifferenceIntegral f v ≤ 4 * ((∫ ξ : Point d, f ξ ^ 2) / weyl d 1 ((d : ℝ) / 2)) := by
  have hm := integral_mono (integrable_realSymbolDifference hf hi v)
    ((hi.add (hi.comp_add_right v)).const_mul (2 : ℝ)) (realSymbolDifference_le_size f v)
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul, integral_add hi (hi.comp_add_right v),
    integral_add_right_eq_self (fun ξ : Point d => f ξ ^ 2) v] at hm
  have hW : 0 < weyl d 1 ((d : ℝ) / 2) := weyl_pos d (by norm_num)
    (by
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd
      exact div_pos hdR (by norm_num))
  exact (div_le_div_of_nonneg_right hm hW.le).trans_eq (by ring)

def realPositionKernelSq (Ω : Opens (Point d)) (f : Point d → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal ((f ξ - f η) ^ 2 * ‖positionKernel Ω ξ η‖ ^ 2)

theorem realPositionKernelSq_eq_displacement (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {f : Point d → ℝ} (hf : Continuous f) :
    realPositionKernelSq Ω f =
      ∫⁻ v : Point d, ∫⁻ ξ : Point d, ENNReal.ofReal
        (realSymbolDifference f v ξ * ‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
  unfold realPositionKernelSq
  have hshift (ξ : Point d) :
      (∫⁻ η : Point d, ENNReal.ofReal ((f ξ - f η) ^ 2 * ‖positionKernel Ω ξ η‖ ^ 2)) =
        ∫⁻ v : Point d, ENNReal.ofReal (realSymbolDifference f v ξ * ‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
    rw [← lintegral_add_left_eq_self (μ := volume) (fun η : Point d =>
      ENNReal.ofReal ((f ξ - f η) ^ 2 * ‖positionKernel Ω ξ η‖ ^ 2)) ξ]
    apply lintegral_congr
    intro v
    rw [norm_positionKernel_swap Ω ξ (ξ + v)]
    simp only [positionKernel, add_sub_cancel_left, realSymbolDifference]
  simp_rw [hshift]
  apply lintegral_lintegral_swap
  have hF := continuous_fourierIntegral (integrable_positionIndicator Ω hfinite)
  exact (ENNReal.measurable_ofReal.comp
    ((((hf.comp continuous_fst).sub (hf.comp (continuous_fst.add continuous_snd))).pow 2).measurable.mul
      ((hF.comp continuous_snd).norm.pow 2).measurable)).aemeasurable

theorem realPositionKernelSq_eq_scalar (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 0 < d) {f : Point d → ℝ} (hf : Continuous f) (hi : Integrable (fun ξ => f ξ ^ 2)) :
    realPositionKernelSq Ω f = ENNReal.ofReal
      (domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
        (∫ v, realSymbolDifferenceIntegral f v ∂indicatorSpectrum Ω hfinite)) := by
  let W := weyl d 1 ((d : ℝ) / 2)
  have hW : 0 < W := weyl_pos d (by norm_num)
    (by
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd
      exact div_pos hdR (by norm_num))
  have hV := domainVolume_pos hpos hfinite
  rw [realPositionKernelSq_eq_displacement Ω hfinite hf]
  have hinner (v : Point d) :
      (∫⁻ ξ : Point d, ENNReal.ofReal (realSymbolDifference f v ξ * ‖𝓕 (positionIndicator Ω) v‖ ^ 2)) =
        ENNReal.ofReal W * ENNReal.ofReal (realSymbolDifferenceIntegral f v) *
          ENNReal.ofReal (‖𝓕 (positionIndicator Ω) v‖ ^ 2) := by
    have hnon (ξ : Point d) : 0 ≤ realSymbolDifference f v ξ := sq_nonneg _
    simp_rw [ENNReal.ofReal_mul (hnon _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_realSymbolDifference hf hi v)
        (Filter.Eventually.of_forall fun ξ => sq_nonneg _)]
    have heq : (∫ ξ : Point d, realSymbolDifference f v ξ) =
        W * realSymbolDifferenceIntegral f v := by
      unfold realSymbolDifferenceIntegral
      exact (mul_div_cancel₀ _ hW.ne').symm
    rw [heq, ENNReal.ofReal_mul hW.le]
  simp_rw [hinner]
  have hpoint : (fun v : Point d => ENNReal.ofReal W *
      ENNReal.ofReal (realSymbolDifferenceIntegral f v) * ENNReal.ofReal (‖𝓕 (positionIndicator Ω) v‖ ^ 2))
      =ᵐ[volume] fun v => ENNReal.ofReal W *
        ENNReal.ofReal (realSymbolDifferenceIntegral f v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) := by
    filter_upwards [fourier_domainIndicator_positionIndicator Ω hfinite] with v hv
    rw [hv, ENNReal.ofReal_mul (realSymbolDifferenceIntegral_nonneg f v), mul_assoc]
  rw [lintegral_congr_ae hpoint, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hiF : Integrable (fun v : Point d =>
      realSymbolDifferenceIntegral f v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) := by
    apply (integrable_norm_sq (𝓕 (domainIndicator Ω hfinite))).bdd_mul
      (measurable_realSymbolDifferenceIntegral hf).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (realSymbolDifferenceIntegral_nonneg f v)]
      exact realSymbolDifferenceIntegral_size_le hd hf hi v
  rw [← ofReal_integral_eq_lintegral_ofReal hiF
    (Filter.Eventually.of_forall fun v => mul_nonneg (realSymbolDifferenceIntegral_nonneg f v) (sq_nonneg _)),
    integral_indicatorSpectrum, ← ENNReal.ofReal_mul hW.le]
  congr 1
  change W * (∫ v : Point d, realSymbolDifferenceIntegral f v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) =
    domainVolume (Ω : Set (Point d)) * W *
      ((∫ v : Point d, realSymbolDifferenceIntegral f v * ‖𝓕 (domainIndicator Ω hfinite) v‖ ^ 2) /
        domainVolume (Ω : Set (Point d)))
  field_simp

theorem realPositionCommutator_hilbertSchmidtSq_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {f : Point d → ℝ}
    (m : BoundedSymbol (Point d)) (hm : ∀ ξ, m.symbol ξ = (f ξ : ℂ)) :
    hilbertSchmidtSq (positionCommutator Ω m) = realPositionKernelSq Ω f := by
  rw [positionCommutator_hilbertSchmidtSq_eq Ω hfinite]
  unfold realPositionKernelSq
  apply lintegral_congr
  intro ξ
  apply lintegral_congr
  intro η
  rw [hm ξ, hm η, norm_mul, mul_pow, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem integral_displacement_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    {F : Point d → ℝ} (hF : Measurable F) (hF0 : ∀ v, 0 ≤ F v)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hsmall : ∀ v, momentumLength v ≤ 1 → F v ≤ C₁ * momentumLength v ^ 2)
    (hsize : ∀ v, F v ≤ C₂) :
    (∫ v, F v ∂indicatorSpectrum Ω hfinite) ≤
      (6 * C₁ + C₂ / tailHeatDeficit 1) * normalizedHeatLoss Ω hfinite (1 / 4) := by
  let := indicatorSpectrum_isProbability Ω hfinite hpos
  have hi : Integrable F (indicatorSpectrum Ω hfinite) := by
    apply (integrable_const C₂).mono' hF.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 v)]
      exact hsize v
  have hpoint (v : Point d) : F v ≤
      C₁ * smallDisplacementProfile 1 v + C₂ * spectrumTailProfile 1 v := by
    by_cases hv : momentumLength v ≤ 1
    · rw [smallDisplacementProfile, indicator_of_mem hv]
      exact (hsmall v hv).trans (le_add_of_nonneg_right
        (mul_nonneg hC₂ (spectrumTailProfile_nonneg 1 v)))
    · rw [spectrumTailProfile, indicator_of_mem (lt_of_not_ge hv), mul_one]
      exact (hsize v).trans (le_add_of_nonneg_left
        (mul_nonneg hC₁ (smallDisplacementProfile_nonneg 1 v)))
  have hi₁ := (integrable_smallDisplacementProfile Ω hfinite hpos 1).const_mul C₁
  have hi₂ := (integrable_spectrumTailProfile Ω hfinite hpos 1).const_mul C₂
  have hm := integral_mono hi (hi₁.add hi₂) hpoint
  simp only [Pi.add_apply] at hm
  rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul] at hm
  exact (hm.trans (add_le_add
    (mul_le_mul_of_nonneg_left
      (smallDisplacementMoment_le Ω hfinite hpos (by norm_num : (0 : ℝ) < 1) le_rfl) hC₁)
    (mul_le_mul_of_nonneg_left
      (integral_spectrumTailProfile_le Ω hfinite hpos (by norm_num : (0 : ℝ) < 1)) hC₂))).trans_eq (by ring)

theorem realPositionCommutator_hilbertSchmidtSq_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 0 < d) {f : Point d → ℝ} (hf : Continuous f) (hi : Integrable (fun ξ => f ξ ^ 2))
    (m : BoundedSymbol (Point d)) (hm : ∀ ξ, m.symbol ξ = (f ξ : ℂ))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hsmall : ∀ v, momentumLength v ≤ 1 →
      realSymbolDifferenceIntegral f v ≤ C₁ * momentumLength v ^ 2)
    (hsize : ∀ v, realSymbolDifferenceIntegral f v ≤ C₂) :
    hilbertSchmidtSq (positionCommutator Ω m) ≤ ENNReal.ofReal
      ((6 * C₁ + C₂ / tailHeatDeficit 1) * domainVolume (Ω : Set (Point d)) *
        weyl d 1 ((d : ℝ) / 2) * normalizedHeatLoss Ω hfinite (1 / 4)) := by
  rw [realPositionCommutator_hilbertSchmidtSq_eq Ω hfinite m hm,
    realPositionKernelSq_eq_scalar Ω hfinite hpos hd hf hi]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left
    (integral_displacement_heat_le Ω hfinite hpos
      (measurable_realSymbolDifferenceIntegral hf) (realSymbolDifferenceIntegral_nonneg f)
      hC₁ hC₂ hsmall hsize)
    (mul_nonneg (domainVolume_pos hpos hfinite).le
      (weyl_pos d (by norm_num)
        (by
          have hdR : (0 : ℝ) < d := by exact_mod_cast hd
          exact div_pos hdR (by norm_num))).le)).trans_eq (by ring)

end HighDimensionalNeumannPolya
