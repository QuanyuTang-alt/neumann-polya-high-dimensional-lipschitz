module

public import HighDimensionalNeumannPolya.FourierIdentification
public import HighDimensionalNeumannPolya.L2Multiplier
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
Actual spatial translations on Euclidean `L²`, and their Fourier phases.
The phase has the sign appropriate to `f(x + y)` in the `2π` convention.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def spatialTranslation (y : Point d) (f : FreeL2 d) : FreeL2 d :=
  Lp.compMeasurePreserving (fun x => x + y) (measurePreserving_add_right volume y) f

theorem spatialTranslation_coeFn (y : Point d) (f : FreeL2 d) :
    spatialTranslation y f =ᵐ[volume] fun x => f (x + y) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume y)

theorem norm_spatialTranslation (y : Point d) (f : FreeL2 d) :
    ‖spatialTranslation y f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_add_right volume y)

theorem continuous_spatialTranslation (f : FreeL2 d) :
    Continuous (fun y => spatialTranslation y f) := by
  let g : Point d → C(Point d, Point d) := fun y => ⟨fun x => x + y,
    continuous_id.add continuous_const⟩
  change Continuous (fun y => Lp.compMeasurePreserving (g y) _ f)
  apply continuous_const.compMeasurePreservingLp
    (g := g) ?_ (fun y => measurePreserving_add_right volume y)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  exact ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_snd.add continuous_fst)

def translationPhase (y ξ : Point d) : ℂ := Real.fourierChar ⟪y, ξ⟫_ℝ

theorem norm_translationPhase (y ξ : Point d) :
    ‖translationPhase y ξ‖ = 1 :=
  Circle.norm_coe _

theorem continuous_translationPhase :
    Continuous (fun p : Point d × Point d => translationPhase p.1 p.2) := by
  exact continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_snd))

def translationPhaseSymbol (y : Point d) : BoundedSymbol (Point d) where
  symbol := translationPhase y
  measurable := (continuous_translationPhase.comp (continuous_const.prodMk continuous_id)).measurable
  bound := 1
  norm_le ξ := (norm_translationPhase y ξ).le

theorem fourier_spatialTranslation (y : Point d) (f : FreeL2 d)
    (hf : Integrable (f : Point d → ℂ)) :
    𝓕 (spatialTranslation y f) = (translationPhaseSymbol y).operator volume (𝓕 f) := by
  have htrans : Integrable (spatialTranslation y f : Point d → ℂ) :=
    (hf.comp_add_right y).congr (spatialTranslation_coeFn y f).symm
  have he : 𝓕 (fun x => f (x + y)) =
      fun ξ => translationPhase y ξ * 𝓕 (f : Point d → ℂ) ξ := by
    have h := VectorFourier.fourierIntegral_comp_add_right
      Real.fourierChar volume (innerₗ (Point d)) (f : Point d → ℂ) y
    exact h
  apply Lp.ext
  filter_upwards [fourierL2_ae_eq_integral (spatialTranslation y f) htrans,
    fourierL2_ae_eq_integral f hf,
    (translationPhaseSymbol y).operator_coeFn volume (𝓕 f)] with ξ ht hf' hm
  rw [ht, Real.fourier_congr_ae (spatialTranslation_coeFn y f) ξ, he, hm, hf']
  rfl

theorem norm_spatialTranslation_sub_sq (y : Point d) (f : FreeL2 d)
    (hf : Integrable (f : Point d → ℂ)) :
    ‖spatialTranslation y f - f‖ ^ 2 =
      ∫ ξ, ‖translationPhase y ξ - 1‖ ^ 2 * ‖(𝓕 f) ξ‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq (spatialTranslation y f - f),
    FourierTransform.fourier_sub, fourier_spatialTranslation y f hf,
    ← integral_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub ((translationPhaseSymbol y).operator volume (𝓕 f)) (𝓕 f),
    (translationPhaseSymbol y).operator_coeFn volume (𝓕 f)] with ξ hs hm
  rw [hs]
  change ‖(translationPhaseSymbol y).operator volume (𝓕 f) ξ - (𝓕 f) ξ‖ ^ 2 = _
  rw [hm]
  change ‖translationPhase y ξ * (𝓕 f) ξ - (𝓕 f) ξ‖ ^ 2 = _
  have he : translationPhase y ξ * (𝓕 f) ξ - (𝓕 f) ξ =
      (translationPhase y ξ - 1) * (𝓕 f) ξ := by ring
  rw [he, norm_mul, mul_pow]

end HighDimensionalNeumannPolya
