module

public import HighDimensionalNeumannPolya.FourierKernel
public import HighDimensionalNeumannPolya.GaussianHeatLoss

/-!
The Gaussian heat average of the actual position indicator is bounded
by one and integrable on every finite-volume open set. Its ordinary
Fourier transform is exactly the free heat symbol times the indicator
transform, with mathlib's physical momentum normalization.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform ProbabilityTheory
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem measurable_positionIndicator (Ω : Opens (Point d)) :
    Measurable (positionIndicator Ω) :=
  measurable_const.indicator Ω.isOpen.measurableSet

theorem norm_positionIndicator_le_one (Ω : Opens (Point d)) (x : Point d) :
    ‖positionIndicator Ω x‖ ≤ 1 := by
  by_cases hx : x ∈ (Ω : Set (Point d)) <;> simp [positionIndicator, hx]

def gaussianTranslatedIndicator (Ω : Opens (Point d)) (s : ℝ≥0)
    (z x : Point d) : ℂ :=
  positionIndicator Ω (x + heatDisplacement s z)

theorem measurable_gaussianTranslatedIndicator (Ω : Opens (Point d)) (s : ℝ≥0) :
    Measurable (fun p : Point d × Point d => gaussianTranslatedIndicator Ω s p.1 p.2) :=
  (measurable_positionIndicator Ω).comp
    (continuous_snd.add ((continuous_heatDisplacement s).comp continuous_fst)).measurable

theorem integrable_gaussianTranslatedIndicator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) :
    Integrable (fun p : Point d × Point d => gaussianTranslatedIndicator Ω s p.1 p.2)
      ((stdGaussian (Point d)).prod volume) := by
  apply (integrable_prod_iff
    (measurable_gaussianTranslatedIndicator Ω s).aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall fun z =>
      (integrable_positionIndicator Ω hfinite).comp_add_right (heatDisplacement s z)
  · have he (z : Point d) :
        (∫ x : Point d, ‖gaussianTranslatedIndicator Ω s z x‖) =
          ∫ x : Point d, ‖positionIndicator Ω x‖ :=
      integral_add_right_eq_self (fun x : Point d => ‖positionIndicator Ω x‖)
        (heatDisplacement s z)
    simp_rw [he]
    exact integrable_const _

def heatPositionIndicator (Ω : Opens (Point d)) (s : ℝ≥0) (x : Point d) : ℂ :=
  ∫ z, gaussianTranslatedIndicator Ω s z x ∂stdGaussian (Point d)

theorem measurable_heatPositionIndicator (Ω : Opens (Point d)) (s : ℝ≥0) :
    Measurable (heatPositionIndicator Ω s) :=
  (measurable_gaussianTranslatedIndicator Ω s).stronglyMeasurable.integral_prod_left'.measurable

theorem integrable_heatPositionIndicator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) :
    Integrable (heatPositionIndicator Ω s) :=
  (integrable_gaussianTranslatedIndicator Ω hfinite s).integral_prod_right

theorem integrable_gaussianTranslatedIndicator_at (Ω : Opens (Point d))
    (s : ℝ≥0) (x : Point d) :
    Integrable (fun z => gaussianTranslatedIndicator Ω s z x) (stdGaussian (Point d)) := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact ((measurable_gaussianTranslatedIndicator Ω s).comp
      (measurable_id.prodMk (measurable_const (a := x)))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => norm_positionIndicator_le_one Ω _

theorem norm_heatPositionIndicator_le_one (Ω : Opens (Point d))
    (s : ℝ≥0) (x : Point d) : ‖heatPositionIndicator Ω s x‖ ≤ 1 := by
  have hi := integrable_gaussianTranslatedIndicator_at Ω s x
  exact (norm_integral_le_integral_norm _).trans (by
    have h := integral_mono hi.norm
      (integrable_const (1 : ℝ) : Integrable (fun _ : Point d => (1 : ℝ))
        (stdGaussian (Point d))) (fun z => norm_positionIndicator_le_one Ω _)
    simpa only [integral_const, probReal_univ, one_smul] using h)

theorem integrable_gaussianForwardIndicator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) (ξ : Point d) :
    Integrable (fun p : Point d × Point d =>
      forwardPhase p.2 ξ * gaussianTranslatedIndicator Ω s p.1 p.2)
        ((stdGaussian (Point d)).prod volume) := by
  apply (integrable_gaussianTranslatedIndicator Ω hfinite s).norm.mono'
  · exact ((continuous_forwardPhase ξ).comp continuous_snd).aestronglyMeasurable.mul
      (measurable_gaussianTranslatedIndicator Ω s).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p => by
      rw [norm_mul, norm_forwardPhase, one_mul]

theorem fourier_heatPositionIndicator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) (ξ : Point d) :
    𝓕 (heatPositionIndicator Ω s) ξ =
      (heatSymbol s ξ : ℂ) * 𝓕 (positionIndicator Ω) ξ := by
  change (∫ x, forwardPhase x ξ * heatPositionIndicator Ω s x) = _
  have hinner (x : Point d) :
      forwardPhase x ξ * heatPositionIndicator Ω s x =
        ∫ z, forwardPhase x ξ * gaussianTranslatedIndicator Ω s z x ∂stdGaussian (Point d) := by
    rw [heatPositionIndicator, integral_const_mul]
  simp_rw [hinner]
  have hswap : Integrable (fun p : Point d × Point d =>
      forwardPhase p.1 ξ * gaussianTranslatedIndicator Ω s p.2 p.1)
        (volume.prod (stdGaussian (Point d))) := by
    exact (integrable_gaussianForwardIndicator Ω hfinite s ξ).swap.congr
      (Filter.Eventually.of_forall fun _ => rfl)
  rw [integral_integral_swap hswap]
  have hshift (z : Point d) :
      (∫ x, forwardPhase x ξ * gaussianTranslatedIndicator Ω s z x) =
        translationPhase (heatDisplacement s z) ξ * 𝓕 (positionIndicator Ω) ξ := by
    exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ (Point d)) (positionIndicator Ω) (heatDisplacement s z)) ξ
  simp_rw [hshift]
  rw [integral_mul_const, integral_gaussian_translationPhase]

def heatPositionSymbol (Ω : Opens (Point d)) (s : ℝ≥0) : BoundedSymbol (Point d) where
  symbol := heatPositionIndicator Ω s
  measurable := measurable_heatPositionIndicator Ω s
  bound := 1
  norm_le x := norm_heatPositionIndicator_le_one Ω s x

theorem memLp_heatPositionIndicator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) :
    MemLp (heatPositionIndicator Ω s) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_heatPositionIndicator Ω s).aestronglyMeasurable).mpr
  apply (integrable_heatPositionIndicator Ω hfinite s).norm.mono'
  · exact (measurable_heatPositionIndicator Ω s).aestronglyMeasurable.norm.pow 2
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := norm_heatPositionIndicator_le_one Ω s x
      nlinarith only [h, norm_nonneg (heatPositionIndicator Ω s x)]

def heatPositionL2 (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) : FreeL2 d :=
  (memLp_heatPositionIndicator Ω hfinite s).toLp _

theorem heatPositionL2_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) :
    heatPositionL2 Ω hfinite s =ᵐ[volume] heatPositionIndicator Ω s :=
  (memLp_heatPositionIndicator Ω hfinite s).coeFn_toLp

theorem heatPositionL2_eq_freeHeat (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) :
    heatPositionL2 Ω hfinite s = freeHeat s (domainIndicator Ω hfinite) := by
  have hi : Integrable (heatPositionL2 Ω hfinite s : Point d → ℂ) :=
    (integrable_heatPositionIndicator Ω hfinite s).congr (heatPositionL2_coeFn Ω hfinite s).symm
  have hf : 𝓕 (heatPositionL2 Ω hfinite s) =
      heatMultiplier s (𝓕 (domainIndicator Ω hfinite)) := by
    apply Lp.ext
    filter_upwards [fourierL2_ae_eq_integral _ hi,
      fourierL2_ae_eq_integral (domainIndicator Ω hfinite) (integrable_domainIndicator Ω hfinite),
      heatMultiplier_coeFn s (𝓕 (domainIndicator Ω hfinite))] with ξ hh hχ hm
    rw [hh, Real.fourier_congr_ae (heatPositionL2_coeFn Ω hfinite s) ξ,
      fourier_heatPositionIndicator Ω hfinite s ξ, hm, hχ]
    congr 1
    apply Real.fourier_congr_ae
    filter_upwards [domainIndicator_coeFn Ω hfinite] with x hx
    rw [hx]
    by_cases h : x ∈ (Ω : Set (Point d)) <;> simp [positionIndicator, realIndicator, h]
  have h := congrArg (fun f : FreeL2 d => 𝓕⁻ f) hf
  simpa only [fourierInv_fourier_eq, freeHeat] using h

end HighDimensionalNeumannPolya
