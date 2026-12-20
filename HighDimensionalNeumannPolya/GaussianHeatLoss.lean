module

public import HighDimensionalNeumannPolya.IndicatorTranslation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Prod

/-!
The free heat deficit is the Gaussian average of squared translation
differences. For indicators, integer dilation costs only the integer
itself, rather than its square.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def heatDisplacement (s : ℝ≥0) (z : Point d) : Point d :=
  Real.sqrt (2 * (s : ℝ)) • z

theorem continuous_heatDisplacement (s : ℝ≥0) :
    Continuous (heatDisplacement (d := d) s) := by
  unfold heatDisplacement
  exact (continuous_const (X := Point d) (y := Real.sqrt (2 * (s : ℝ)))).smul
    (continuous_id (X := Point d))

theorem integral_gaussian_translationPhase (s : ℝ≥0) (ξ : Point d) :
    (∫ z, translationPhase (heatDisplacement s z) ξ ∂stdGaussian (Point d)) =
      (heatSymbol s ξ : ℂ) := by
  have hphase (z : Point d) :
      translationPhase (heatDisplacement s z) ξ =
        Complex.exp (⟪z, (2 * Real.pi * Real.sqrt (2 * (s : ℝ))) • ξ⟫_ℝ * Complex.I) := by
    simp only [translationPhase, heatDisplacement, Real.fourierChar_apply,
      real_inner_smul_left, real_inner_smul_right]
    congr 1
    push_cast
    ring
  simp_rw [hphase]
  rw [← charFun_apply, charFun_stdGaussian]
  have hn : ‖(2 * Real.pi * Real.sqrt (2 * (s : ℝ))) • ξ‖ ^ 2 =
      8 * Real.pi ^ 2 * (s : ℝ) * ‖ξ‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (by positivity)]
    ring
  rw [← Complex.ofReal_pow, hn]
  change Complex.exp _ = (Real.exp (-(4 * Real.pi ^ 2 * (s : ℝ) * ‖ξ‖ ^ 2)) : ℂ)
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem norm_translationPhase_sub_one_le_two (y ξ : Point d) :
    ‖translationPhase y ξ - 1‖ ≤ 2 := by
  simpa only [norm_translationPhase, norm_one, one_add_one_eq_two] using
    norm_sub_le (translationPhase y ξ) (1 : ℂ)

theorem integrable_gaussian_translationPhase (s : ℝ≥0) (ξ : Point d) :
    Integrable (fun z => translationPhase (heatDisplacement s z) ξ)
      (stdGaussian (Point d)) := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact (continuous_translationPhase.comp
      ((continuous_heatDisplacement s).prodMk continuous_const)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => (norm_translationPhase _ ξ).le

theorem integrable_gaussian_phaseDifference (s : ℝ≥0) (ξ : Point d) :
    Integrable (fun z => ‖translationPhase (heatDisplacement s z) ξ - 1‖ ^ 2)
      (stdGaussian (Point d)) := by
  apply (integrable_const (4 : ℝ)).mono'
  · exact ((continuous_translationPhase.comp
      ((continuous_heatDisplacement s).prodMk continuous_const)).sub
        continuous_const).norm.pow 2 |>.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := norm_translationPhase_sub_one_le_two (heatDisplacement s z) ξ
      nlinarith only [h, norm_nonneg (translationPhase (heatDisplacement s z) ξ - 1)]

theorem integral_gaussian_phaseDifference (s : ℝ≥0) (ξ : Point d) :
    (∫ z, ‖translationPhase (heatDisplacement s z) ξ - 1‖ ^ 2
      ∂stdGaussian (Point d)) = 2 * (1 - heatSymbol s ξ) := by
  simp_rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one (norm_translationPhase _ _)]
  rw [integral_const_mul]
  change 2 * (∫ z, 1 - RCLike.re (translationPhase (heatDisplacement s z) ξ)
    ∂stdGaussian (Point d)) = _
  rw [integral_sub (integrable_const (1 : ℝ))
    (integrable_gaussian_translationPhase s ξ).re, integral_const]
  rw [integral_re (integrable_gaussian_translationPhase s ξ),
    integral_gaussian_translationPhase]
  simp only [probReal_univ, one_smul]
  change 2 * (1 - (heatSymbol s ξ : ℂ).re) = _
  rw [Complex.ofReal_re]

theorem integrable_gaussian_translationKernel (s : ℝ≥0) (f : FreeL2 d) :
    Integrable (fun p : Point d × Point d =>
      ‖translationPhase (heatDisplacement s p.1) p.2 - 1‖ ^ 2 * ‖(𝓕 f) p.2‖ ^ 2)
      ((stdGaussian (Point d)).prod volume) := by
  apply ((integrable_norm_sq (𝓕 f)).comp_snd (stdGaussian (Point d))).const_mul 4 |>.mono'
  · exact ((continuous_translationPhase.comp
      (((continuous_heatDisplacement s).comp continuous_fst).prodMk continuous_snd)).sub
      continuous_const).norm.pow 2 |>.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (𝓕 f)).norm.pow 2).comp_snd
  · exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h : ‖translationPhase (heatDisplacement s p.1) p.2 - 1‖ ^ 2 ≤ 4 := by
        have hn := norm_translationPhase_sub_one_le_two (heatDisplacement s p.1) p.2
        nlinarith only [hn, norm_nonneg (translationPhase (heatDisplacement s p.1) p.2 - 1)]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem integral_gaussian_translationDifference (s : ℝ≥0) (f : FreeL2 d)
    (hf : Integrable (f : Point d → ℂ)) :
    (∫ z, ‖spatialTranslation (heatDisplacement s z) f - f‖ ^ 2
      ∂stdGaussian (Point d)) = 2 * (‖f‖ ^ 2 - heatPairing s f) := by
  simp_rw [norm_spatialTranslation_sub_sq _ f hf]
  rw [integral_integral_swap (integrable_gaussian_translationKernel s f)]
  simp_rw [integral_mul_const, integral_gaussian_phaseDifference]
  calc
    _ = 2 * ∫ ξ, (1 - heatSymbol s ξ) * ‖(𝓕 f) ξ‖ ^ 2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun _ => mul_assoc _ _ _
    _ = _ := by rw [integral_heatDeficit]

theorem integrable_gaussian_indicatorDistance (Ω : TopologicalSpace.Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) :
    Integrable (fun z => indicatorTranslationDistance Ω (heatDisplacement s z))
      (stdGaussian (Point d)) := by
  have h := (integrable_gaussian_translationKernel s (domainIndicator Ω hfinite)).integral_prod_left
  have he (z : Point d) :
      (∫ ξ, ‖translationPhase (heatDisplacement s z) ξ - 1‖ ^ 2 *
        ‖(𝓕 (domainIndicator Ω hfinite)) ξ‖ ^ 2) =
        indicatorTranslationDistance Ω (heatDisplacement s z) := by
    rw [← norm_spatialTranslation_sub_sq _ _ (integrable_domainIndicator Ω hfinite),
      ← indicatorTranslationDistance_eq_norm_sq Ω hfinite]
  simpa only [he] using h

theorem integral_gaussian_indicatorDistance (Ω : TopologicalSpace.Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) :
    (∫ z, indicatorTranslationDistance Ω (heatDisplacement s z) ∂stdGaussian (Point d)) =
      2 * (domainVolume (Ω : Set (Point d)) -
        heatPairing s (domainIndicator Ω hfinite)) := by
  simp_rw [indicatorTranslationDistance_eq_norm_sq Ω hfinite]
  rw [integral_gaussian_translationDifference _ _ (integrable_domainIndicator Ω hfinite),
    norm_domainIndicator_sq]

theorem heatDisplacement_nat_mul_sq (n : ℕ) (s : ℝ≥0) (z : Point d) :
    heatDisplacement ((n : ℝ≥0) ^ 2 * s) z = n • heatDisplacement s z := by
  unfold heatDisplacement
  have hs : Real.sqrt (2 * ((n : ℝ≥0) ^ 2 * s : ℝ≥0)) =
      (n : ℝ) * Real.sqrt (2 * (s : ℝ)) := by
    push_cast
    rw [show 2 * ((n : ℝ) ^ 2 * (s : ℝ)) = (n : ℝ) ^ 2 * (2 * (s : ℝ)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)]
  rw [hs, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ]

theorem indicator_heatDeficit_nat_mul_sq_le (Ω : TopologicalSpace.Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (n : ℕ) (s : ℝ≥0) :
    domainVolume (Ω : Set (Point d)) -
        heatPairing ((n : ℝ≥0) ^ 2 * s) (domainIndicator Ω hfinite) ≤
      (n : ℝ) * (domainVolume (Ω : Set (Point d)) -
        heatPairing s (domainIndicator Ω hfinite)) := by
  have h := integral_mono (integrable_gaussian_indicatorDistance Ω hfinite ((n : ℝ≥0) ^ 2 * s))
    ((integrable_gaussian_indicatorDistance Ω hfinite s).const_mul (n : ℝ))
    (fun z => by
      change indicatorTranslationDistance Ω (heatDisplacement ((n : ℝ≥0) ^ 2 * s) z) ≤
        (n : ℝ) * indicatorTranslationDistance Ω (heatDisplacement s z)
      rw [heatDisplacement_nat_mul_sq]
      exact indicatorTranslationDistance_nsmul_le Ω hfinite n _)
  rw [integral_gaussian_indicatorDistance Ω hfinite ((n : ℝ≥0) ^ 2 * s),
    integral_const_mul (n : ℝ),
    integral_gaussian_indicatorDistance Ω hfinite s] at h
  have h' : 2 * (domainVolume (Ω : Set (Point d)) -
      heatPairing ((n : ℝ≥0) ^ 2 * s) (domainIndicator Ω hfinite)) ≤
      2 * ((n : ℝ) * (domainVolume (Ω : Set (Point d)) -
        heatPairing s (domainIndicator Ω hfinite))) := by
    simpa only [mul_left_comm (n : ℝ) 2] using h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp h'

end HighDimensionalNeumannPolya
