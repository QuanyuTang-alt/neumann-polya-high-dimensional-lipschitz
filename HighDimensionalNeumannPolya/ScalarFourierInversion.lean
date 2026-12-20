module

public import HighDimensionalNeumannPolya.WaveFirstFunctionalCalculus
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Fourier.Inversion

/-!
Scalar Fourier inversion in the manuscript's angular-frequency convention.
The weight is an actual Schwartz Fourier transform, and all interchanges
with the scalar Taylor integrals are justified by absolute integrability.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped FourierTransform

namespace HighDimensionalNeumannPolya

def angularDilation : ℝ ≃L[ℝ] ℝ where
  toFun x := (2 * Real.pi) * x
  invFun x := (2 * Real.pi)⁻¹ * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
  map_add' x y := mul_add _ _ _
  map_smul' c x := by
    change (2 * Real.pi) * (c * x) = c * ((2 * Real.pi) * x)
    ring
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

def angularFourierInput (g : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularDilation g

def angularFourierWeight (g : SchwartzMap ℝ ℂ) : ℝ → ℂ :=
  ⇑(𝓕 (angularFourierInput g) : SchwartzMap ℝ ℂ)

theorem angularFourierWeight_integrable (g : SchwartzMap ℝ ℂ) :
    Integrable (angularFourierWeight g) :=
  (𝓕 (angularFourierInput g)).integrable

theorem angularFourierWeight_continuous (g : SchwartzMap ℝ ℂ) :
    Continuous (angularFourierWeight g) :=
  (𝓕 (angularFourierInput g)).continuous

def angularFourierTransform (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp ((↑(-x * u) : ℂ) * Complex.I) • g x

theorem angularFourierWeight_eq (g : SchwartzMap ℝ ℂ) (u : ℝ) :
    angularFourierWeight g u =
      (2 * Real.pi)⁻¹ • angularFourierTransform g u := by
  change (𝓕 (angularFourierInput g : ℝ → ℂ)) u = _
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, Complex.exp ((↑(-2 * Real.pi * x * u) : ℂ) * Complex.I) •
    g ((2 * Real.pi) * x)) = _
  have he : (fun x : ℝ => Complex.exp ((↑(-2 * Real.pi * x * u) : ℂ) * Complex.I) •
      g ((2 * Real.pi) * x)) =
      (fun x : ℝ => (fun y : ℝ =>
        Complex.exp ((↑(-y * u) : ℂ) * Complex.I) • g y) ((2 * Real.pi) * x)) := by
    funext x
    dsimp only
    rw [show -2 * Real.pi * x * u = -((2 * Real.pi) * x) * u by ring]
  rw [he]
  simpa only [abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹),
    angularFourierTransform] using
      Measure.integral_comp_mul_left
        (fun y : ℝ => Complex.exp ((↑(-y * u) : ℂ) * Complex.I) • g y) (2 * Real.pi)

theorem angularFourierWeight_norm_integral (g : SchwartzMap ℝ ℂ) :
    (∫ u : ℝ, ‖angularFourierWeight g u‖) =
      (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform g u‖) := by
  simp_rw [angularFourierWeight_eq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  rw [integral_const_mul]

theorem angularFourierWeight_inversion (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    (∫ u : ℝ, angularFourierWeight g u * scalarWave u (x : ℂ)) = g x := by
  have hi := (angularFourierInput g).integrable.fourierInv_fourier_eq
    (𝓕 (angularFourierInput g)).integrable
    ((angularFourierInput g).continuous.continuousAt (x := x / (2 * Real.pi)))
  rw [Real.fourierInv_eq'] at hi
  have he : (∫ u : ℝ, angularFourierWeight g u * scalarWave u (x : ℂ)) =
      ∫ u : ℝ, Complex.exp ((↑(2 * Real.pi *
        inner ℝ u (x / (2 * Real.pi))) * Complex.I)) •
          (𝓕 (angularFourierInput g : ℝ → ℂ)) u := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by
      dsimp only
      rw [scalarWave, smul_eq_mul, mul_comm (angularFourierWeight g u)]
      congr 1
      simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul,
        Complex.ofReal_div]
      field_simp
  rw [he, hi]
  change g ((2 * Real.pi) * (x / (2 * Real.pi))) = g x
  congr 1
  field_simp

theorem scalarFourierFirst_eq_interval {w : ℝ → ℂ} (hw : Integrable w)
    (hwc : Continuous w) (x : ℝ) :
    scalarFourierFirst w (x : ℂ) =
      ∫ r in (0 : ℝ)..1, (∫ u : ℝ, w u * scalarWave u ((r * x : ℝ) : ℂ)) * (x : ℂ) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      w p.2 • (scalarWave (p.1 * p.2) (x : ℂ) * (x : ℂ))) :=
    (hwc.comp continuous_snd).smul
      ((scalarWave_continuous.comp
        ((continuous_fst.mul continuous_snd).prodMk continuous_const)).mul continuous_const)
  have hk : IntegrableOn (fun _ : ℝ => ‖(x : ℂ)‖) (uIoc (0 : ℝ) 1) volume :=
    continuous_const.integrableOn_Icc.mono_set (by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Ioc_subset_Icc_self)
  have hp : Integrable (fun p : ℝ × ℝ =>
      w p.2 • (scalarWave (p.1 * p.2) (x : ℂ) * (x : ℂ)))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod volume) := by
    apply (hk.mul_prod hw.norm).mono' hc.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      rw [norm_smul, norm_mul, scalarWave_norm_of_im_zero (by simp), one_mul, mul_comm]
  rw [scalarFourierFirst]
  simp_rw [scalarWaveTaylorFirst, ← intervalIntegral.integral_smul]
  rw [← intervalIntegral_integral_swap hp]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    have he : scalarWave (r * u) (x : ℂ) = scalarWave u ((r * x : ℝ) : ℂ) := by
      unfold scalarWave
      simp only [Complex.ofReal_mul]
      congr 1
      ring
    rw [smul_eq_mul, he, mul_assoc]

theorem scalarFourierTest_eq_interval {w : ℝ → ℂ} (hw : Integrable w)
    (hwc : Continuous w) (x : ℝ) :
    scalarFourierTest w (x : ℂ) =
      ∫ r in (0 : ℝ)..1, ((1 - r : ℝ) : ℂ) •
        ((∫ u : ℝ, w u * scalarWave u ((r * x : ℝ) : ℂ)) * (x : ℂ) ^ 2) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      w p.2 • (((1 - p.1 : ℝ) : ℂ) •
        (scalarWave (p.1 * p.2) (x : ℂ) * (x : ℂ) ^ 2))) :=
    (hwc.comp continuous_snd).smul
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).smul
        ((scalarWave_continuous.comp
          ((continuous_fst.mul continuous_snd).prodMk continuous_const)).mul continuous_const))
  have hk : IntegrableOn (fun r : ℝ => ‖((1 - r : ℝ) : ℂ)‖ * ‖(x : ℂ)‖ ^ 2)
      (uIoc (0 : ℝ) 1) volume :=
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).norm.mul
      continuous_const).integrableOn_Icc).mono_set (by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Ioc_subset_Icc_self)
  have hp : Integrable (fun p : ℝ × ℝ =>
      w p.2 • (((1 - p.1 : ℝ) : ℂ) •
        (scalarWave (p.1 * p.2) (x : ℂ) * (x : ℂ) ^ 2)))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod volume) := by
    apply (hk.mul_prod hw.norm).mono' hc.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      rw [norm_smul, norm_smul, norm_mul, norm_pow,
        scalarWave_norm_of_im_zero (by simp), one_mul]
      exact le_of_eq (by ring)
  rw [scalarFourierTest]
  simp_rw [scalarWaveTaylorSecond, ← intervalIntegral.integral_smul]
  rw [← intervalIntegral_integral_swap hp]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [← integral_mul_const, ← integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    have he : scalarWave (r * u) (x : ℂ) = scalarWave u ((r * x : ℝ) : ℂ) := by
      unfold scalarWave
      simp only [Complex.ofReal_mul]
      congr 1
      ring
    rw [smul_comm (w u), smul_eq_mul (w u), he, mul_assoc]

theorem scalarFourierFirst_angular (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    scalarFourierFirst (angularFourierWeight g) (x : ℂ) =
      ∫ r in (0 : ℝ)..1, g (r * x) * (x : ℂ) := by
  rw [scalarFourierFirst_eq_interval (angularFourierWeight_integrable g)
    (angularFourierWeight_continuous g)]
  simp_rw [angularFourierWeight_inversion]

theorem scalarFourierTest_angular (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    scalarFourierTest (angularFourierWeight g) (x : ℂ) =
      ∫ r in (0 : ℝ)..1, ((1 - r : ℝ) : ℂ) • (g (r * x) * (x : ℂ) ^ 2) := by
  rw [scalarFourierTest_eq_interval (angularFourierWeight_integrable g)
    (angularFourierWeight_continuous g)]
  simp_rw [angularFourierWeight_inversion]

end HighDimensionalNeumannPolya
