module

public import HighDimensionalNeumannPolya.Heat
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
Identification of the unitary `L²` Fourier transforms with the classical
integrals on `L¹ ∩ L²`.

Adapted in arbitrary dimension, with an additional inverse-transform
statement, from `PlanarEigenvalueComparison/Fourier.lean` in
`QuanyuTang/planar-neumann-dirichlet-comparison-palomar`,
revision `097db4d249e46d6dfff0b1c552243265660282be`, Apache-2.0.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem continuous_fourierIntegral {f : Point d → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem continuous_inverseFourierIntegral {f : Point d → ℂ} (hf : Integrable f) :
    Continuous (𝓕⁻ f) := by
  have h : Continuous (fun x => 𝓕 f (-x)) :=
    (continuous_fourierIntegral hf).comp continuous_neg
  simpa only [← Real.fourierInv_eq_fourier_neg] using h

private theorem integral_fourier_mul_swap {f g : Point d → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x * 𝓕 f x) = ∫ x, 𝓕 g x * f x := by
  have he : (innerₗ (Point d)).flip = innerₗ (Point d) := by
    ext x y
    exact real_inner_comm x y
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ (Point d)) Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf hg
  have hFourier (w : Point d → ℂ) (x : Point d) :
      VectorFourier.fourierIntegral Real.fourierChar volume
        (innerₗ (Point d)) w x = 𝓕 w x := rfl
  simp_rw [he, hFourier, smul_eq_mul] at h
  simpa only [mul_comm] using h

private theorem integral_inverseFourier_mul_swap {f g : Point d → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x * 𝓕⁻ f x) = ∫ x, 𝓕⁻ g x * f x := by
  have he : (-innerₗ (Point d)).flip = -innerₗ (Point d) := by
    ext x y
    simp only [LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply_apply,
      real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -innerₗ (Point d)) Real.continuous_fourierChar
    (show Continuous (fun p : Point d × Point d => -(innerSL ℝ) p.1 p.2) from
      (innerSL ℝ).continuous₂.neg) hf hg
  have hFourier (w : Point d → ℂ) (x : Point d) :
      VectorFourier.fourierIntegral Real.fourierChar volume
        (-innerₗ (Point d)) w x = 𝓕⁻ w x := rfl
  simp_rw [he, hFourier, smul_eq_mul] at h
  simpa only [mul_comm] using h

theorem inverseFourierIntegral_mul_swap {f g : Point d → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x * 𝓕⁻ f x) = ∫ x, 𝓕⁻ g x * f x :=
  integral_inverseFourier_mul_swap hf hg

theorem fourierL2_ae_eq_integral (f : FreeL2 d)
    (hf : Integrable (f : Point d → ℂ)) :
    (𝓕 f : FreeL2 d) =ᵐ[volume] 𝓕 (f : Point d → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num))
    (continuous_fourierIntegral hf).locallyIntegrable
  intro g hg hgcs
  have hgs : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgcs.comp_left rfl
  have hgd : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg
  let φ : 𝓢(Point d, ℂ) := hgs.toSchwartzMap hgd
  have hφ (x : Point d) : φ x = (g x : ℂ) := rfl
  have he := congrArg (fun t : 𝓢'(Point d, ℂ) => t φ)
    (Lp.fourier_toTemperedDistribution_eq f)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.fourier_coe, smul_eq_mul] at he
  have hswap := integral_fourier_mul_swap hf φ.integrable
  simpa only [hφ, Complex.real_smul] using he.symm.trans hswap.symm

theorem inverseFourierL2_ae_eq_integral (f : FreeL2 d)
    (hf : Integrable (f : Point d → ℂ)) :
    (𝓕⁻ f : FreeL2 d) =ᵐ[volume] 𝓕⁻ (f : Point d → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕⁻ f)).locallyIntegrable (by norm_num))
    (continuous_inverseFourierIntegral hf).locallyIntegrable
  intro g hg hgcs
  have hgs : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgcs.comp_left rfl
  have hgd : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg
  let φ : 𝓢(Point d, ℂ) := hgs.toSchwartzMap hgd
  have hφ (x : Point d) : φ x = (g x : ℂ) := rfl
  have he := congrArg (fun t : 𝓢'(Point d, ℂ) => t φ)
    (Lp.fourierInv_toTemperedDistribution_eq f)
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.fourierInv_coe, smul_eq_mul] at he
  have hswap := integral_inverseFourier_mul_swap hf φ.integrable
  simpa only [hφ, Complex.real_smul] using he.symm.trans hswap.symm

end HighDimensionalNeumannPolya
