module

public import HighDimensionalNeumannPolya.Translation
public import HighDimensionalNeumannPolya.DampedPositionMultiplier
public import HighDimensionalNeumannPolya.BoundedSymbolProducts

/-!
Simultaneous momentum translations on the actual Euclidean L² space.
Fourier intertwining holds on all L², by density of Schwartz functions.
Consequently both position and damped kernels commute with translations.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace SchwartzMap

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def spatialTranslationCLM (y : Point d) : FreeL2 d →L[ℂ] FreeL2 d :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + y)
    (measurePreserving_add_right volume y)).toContinuousLinearMap

theorem spatialTranslationCLM_apply (y : Point d) (f : FreeL2 d) :
    spatialTranslationCLM y f = spatialTranslation y f := rfl

theorem fourier_spatialTranslation_L2 (y : Point d) (f : FreeL2 d) :
    𝓕 (spatialTranslation y f) = (translationPhaseSymbol y).operator volume (𝓕 f) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (Point d))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have he := hdense.equalizer
    ((fourierCLM ℂ (FreeL2 d)).continuous.comp (spatialTranslationCLM y).continuous)
    (((translationPhaseSymbol y).operator volume).continuous.comp
      (fourierCLM ℂ (FreeL2 d)).continuous) (by
        funext φ
        change 𝓕 (spatialTranslation y (φ.toLp 2 volume)) = _
        exact fourier_spatialTranslation y _ (φ.integrable.congr (φ.coeFn_toLp 2 volume).symm))
  exact congrFun he f

theorem inverseFourier_spatialTranslation_integrable (y : Point d) (f : FreeL2 d)
    (hf : Integrable (f : Point d → ℂ)) :
    𝓕⁻ (spatialTranslation y f) =
      (translationPhaseSymbol (-y)).operator volume (𝓕⁻ f) := by
  have htrans : Integrable (spatialTranslation y f : Point d → ℂ) :=
    (hf.comp_add_right y).congr (spatialTranslation_coeFn y f).symm
  have he : 𝓕⁻ (fun x => f (x + y)) =
      fun ξ => translationPhase (-y) ξ * 𝓕⁻ (f : Point d → ℂ) ξ := by
    have h := VectorFourier.fourierIntegral_comp_add_right
      Real.fourierChar volume (-innerₗ (Point d)) (f : Point d → ℂ) y
    change 𝓕⁻ (fun x => f (x + y)) =
      fun ξ => (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * 𝓕⁻ (f : Point d → ℂ) ξ at h
    simpa only [translationPhase, inner_neg_left] using h
  apply Lp.ext
  filter_upwards [inverseFourierL2_ae_eq_integral (spatialTranslation y f) htrans,
    inverseFourierL2_ae_eq_integral f hf,
    (translationPhaseSymbol (-y)).operator_coeFn volume (𝓕⁻ f)] with ξ ht hf' hm
  rw [ht, Real.fourierInv_congr_ae (spatialTranslation_coeFn y f) ξ, he, hm, hf']
  rfl

theorem inverseFourier_spatialTranslation_L2 (y : Point d) (f : FreeL2 d) :
    𝓕⁻ (spatialTranslation y f) =
      (translationPhaseSymbol (-y)).operator volume (𝓕⁻ f) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (Point d))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have he := hdense.equalizer
    ((fourierInvCLM ℂ (FreeL2 d)).continuous.comp (spatialTranslationCLM y).continuous)
    (((translationPhaseSymbol (-y)).operator volume).continuous.comp
      (fourierInvCLM ℂ (FreeL2 d)).continuous) (by
        funext φ
        change 𝓕⁻ (spatialTranslation y (φ.toLp 2 volume)) = _
        exact inverseFourier_spatialTranslation_integrable y _
          (φ.integrable.congr (φ.coeFn_toLp 2 volume).symm))
  exact congrFun he f

theorem spatialTranslation_fourierConjugateSymbol (y : Point d)
    (m : BoundedSymbol (Point d)) (f : FreeL2 d) :
    spatialTranslation y (fourierConjugateSymbol m f) =
      fourierConjugateSymbol m (spatialTranslation y f) := by
  have hi : Function.Injective (fun g : FreeL2 d => 𝓕⁻ g) :=
    Function.LeftInverse.injective (fun g => fourier_fourierInv_eq g)
  apply hi
  simp only [inverseFourier_spatialTranslation_L2, fourierConjugateSymbol_apply,
    fourierInv_fourier_eq]
  exact congrArg (fun A : FreeL2 d →L[ℂ] FreeL2 d => A (𝓕⁻ f))
    (boundedSymbol_operator_mul_comm volume (translationPhaseSymbol (-y)) m)

theorem spatialTranslation_positionProjection (Ω : Opens (Point d))
    (y : Point d) (f : FreeL2 d) :
    spatialTranslation y (positionProjection Ω f) =
      positionProjection Ω (spatialTranslation y f) :=
  spatialTranslation_fourierConjugateSymbol y (positionSymbol Ω) f

theorem spatialTranslation_dampedPositionOperator (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) (y : Point d) (f : FreeL2 d) :
    spatialTranslation y (dampedPositionOperator Ω τ hτ f) =
      dampedPositionOperator Ω τ hτ (spatialTranslation y f) :=
  spatialTranslation_fourierConjugateSymbol y (dampedPositionSymbol Ω τ hτ) f

end HighDimensionalNeumannPolya
