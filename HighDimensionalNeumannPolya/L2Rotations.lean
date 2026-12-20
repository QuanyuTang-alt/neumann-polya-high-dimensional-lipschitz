module

public import HighDimensionalNeumannPolya.MomentumTranslations
public import HighDimensionalNeumannPolya.OrthogonalFrame

/-!
Actual orthogonal pullbacks on Euclidean L². Both Fourier transforms
commute with these pullbacks on all L², by Schwartz density. Multiplier
covariance follows from equality of the actual almost-everywhere values.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace SchwartzMap

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def orthogonalPullback (A : Point d ≃ₗᵢ[ℝ] Point d) : FreeL2 d →L[ℂ] FreeL2 d :=
  (Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving).toContinuousLinearMap

theorem orthogonalPullback_coeFn (A : Point d ≃ₗᵢ[ℝ] Point d) (f : FreeL2 d) :
    orthogonalPullback A f =ᵐ[volume] fun x => f (A x) :=
  Lp.coeFn_compMeasurePreserving f A.measurePreserving

theorem norm_orthogonalPullback (A : Point d ≃ₗᵢ[ℝ] Point d) (f : FreeL2 d) :
    ‖orthogonalPullback A f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f A.measurePreserving

theorem orthogonalPullback_mul_inverse (A : Point d ≃ₗᵢ[ℝ] Point d) :
    orthogonalPullback A * orthogonalPullback A.symm = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have h := A.measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (orthogonalPullback_coeFn A.symm f)
  filter_upwards [orthogonalPullback_coeFn A (orthogonalPullback A.symm f), h] with x hx hy
  simp only [Function.comp_apply] at hy
  change orthogonalPullback A (orthogonalPullback A.symm f) x = f x
  rw [hx, hy, A.symm_apply_apply]

theorem orthogonalPullback_inverse_mul (A : Point d ≃ₗᵢ[ℝ] Point d) :
    orthogonalPullback A.symm * orthogonalPullback A = 1 := by
  simpa only [LinearIsometryEquiv.symm_symm] using orthogonalPullback_mul_inverse A.symm

theorem fourier_orthogonalPullback_integrable (A : Point d ≃ₗᵢ[ℝ] Point d)
    (f : FreeL2 d) (hf : Integrable (f : Point d → ℂ)) :
    𝓕 (orthogonalPullback A f) = orthogonalPullback A (𝓕 f) := by
  have ht : Integrable (orthogonalPullback A f : Point d → ℂ) :=
    (A.measurePreserving.integrable_comp_of_integrable hf).congr (orthogonalPullback_coeFn A f).symm
  have hF := A.measurePreserving.quasiMeasurePreserving.ae_eq_comp (fourierL2_ae_eq_integral f hf)
  apply Lp.ext
  filter_upwards [fourierL2_ae_eq_integral (orthogonalPullback A f) ht,
    orthogonalPullback_coeFn A (𝓕 f), hF] with x hx hy hz
  simp only [Function.comp_apply] at hz
  rw [hx, Real.fourier_congr_ae (orthogonalPullback_coeFn A f), hy, hz]
  exact Real.fourier_comp_linearIsometry A _ x

theorem fourier_orthogonalPullback (A : Point d ≃ₗᵢ[ℝ] Point d) (f : FreeL2 d) :
    𝓕 (orthogonalPullback A f) = orthogonalPullback A (𝓕 f) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (Point d))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have he := hdense.equalizer
    ((fourierCLM ℂ (FreeL2 d)).continuous.comp (orthogonalPullback A).continuous)
    ((orthogonalPullback A).continuous.comp (fourierCLM ℂ (FreeL2 d)).continuous) (by
      funext φ
      exact fourier_orthogonalPullback_integrable A _
        (φ.integrable.congr (φ.coeFn_toLp 2 volume).symm))
  exact congrFun he f

theorem inverseFourier_orthogonalPullback (A : Point d ≃ₗᵢ[ℝ] Point d) (f : FreeL2 d) :
    𝓕⁻ (orthogonalPullback A f) = orthogonalPullback A (𝓕⁻ f) := by
  have hi : Function.Injective (fun g : FreeL2 d => 𝓕 g) :=
    Function.LeftInverse.injective (fun g => fourierInv_fourier_eq g)
  apply hi
  change 𝓕 (𝓕⁻ (orthogonalPullback A f)) = 𝓕 (orthogonalPullback A (𝓕⁻ f))
  rw [fourier_fourierInv_eq, fourier_orthogonalPullback, fourier_fourierInv_eq]

def BoundedSymbol.orthogonalPullback (m : BoundedSymbol (Point d))
    (A : Point d ≃ₗᵢ[ℝ] Point d) : BoundedSymbol (Point d) where
  symbol x := m.symbol (A x)
  measurable := m.measurable.comp A.continuous.measurable
  bound := m.bound
  norm_le x := m.norm_le (A x)

theorem orthogonalPullback_multiplier (A : Point d ≃ₗᵢ[ℝ] Point d)
    (m : BoundedSymbol (Point d)) :
    orthogonalPullback A * m.operator volume =
      (m.orthogonalPullback A).operator volume * orthogonalPullback A := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hm := A.measurePreserving.quasiMeasurePreserving.ae_eq_comp (m.operator_coeFn volume f)
  filter_upwards [orthogonalPullback_coeFn A (m.operator volume f), hm,
    (m.orthogonalPullback A).operator_coeFn volume (orthogonalPullback A f),
    orthogonalPullback_coeFn A f] with x hx hy hz hw
  simp only [Function.comp_apply] at hy
  change orthogonalPullback A (m.operator volume f) x =
    (m.orthogonalPullback A).operator volume (orthogonalPullback A f) x
  rw [hx, hy, hz, hw]
  rfl

theorem orthogonalPullback_fourierConjugateSymbol (A : Point d ≃ₗᵢ[ℝ] Point d)
    (m : BoundedSymbol (Point d)) :
    orthogonalPullback A * fourierConjugateSymbol m =
      fourierConjugateSymbol (m.orthogonalPullback A) * orthogonalPullback A := by
  apply ContinuousLinearMap.ext
  intro f
  change orthogonalPullback A (fourierConjugateSymbol m f) =
    fourierConjugateSymbol (m.orthogonalPullback A) (orthogonalPullback A f)
  rw [fourierConjugateSymbol_apply, ← fourier_orthogonalPullback]
  have hm := congrArg (fun T : FreeL2 d →L[ℂ] FreeL2 d => T (𝓕⁻ f))
    (orthogonalPullback_multiplier A m)
  change orthogonalPullback A (m.operator volume (𝓕⁻ f)) =
    (m.orthogonalPullback A).operator volume (orthogonalPullback A (𝓕⁻ f)) at hm
  rw [hm, ← inverseFourier_orthogonalPullback]
  rfl

end HighDimensionalNeumannPolya
