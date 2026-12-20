module

public import HighDimensionalNeumannPolya.WaveFourier
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
Identification of the nonsingular Fourier Taylor integrals with the
complex continuous functional calculus on self-adjoint operators.
The scalar integral is meaningful at zero Fourier frequency.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

def scalarWave (u : ℝ) (z : ℂ) : ℂ := Complex.exp ((u : ℂ) * Complex.I * z)

def scalarWaveTaylorSecond (u : ℝ) (z : ℂ) : ℂ :=
  ∫ r in (0 : ℝ)..1, ((1 - r : ℝ) : ℂ) • (scalarWave (r * u) z * z ^ 2)

def scalarFourierTest (w : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u, w u • scalarWaveTaylorSecond u z

theorem scalarWave_continuous : Continuous (fun p : ℝ × ℂ => scalarWave p.1 p.2) := by
  unfold scalarWave
  fun_prop

theorem scalarWaveTaylorSecond_continuous :
    Continuous (fun p : ℝ × ℂ => scalarWaveTaylorSecond p.1 p.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold scalarWave
  fun_prop

theorem scalarWave_norm_of_im_zero {z : ℂ} (hz : z.im = 0) (u : ℝ) :
    ‖scalarWave u z‖ = 1 := by
  rw [scalarWave, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, hz]
  norm_num

theorem scalarWaveTaylorSecond_norm_le {z : ℂ} (hz : z.im = 0) (u : ℝ) :
    ‖scalarWaveTaylorSecond u z‖ ≤ ‖z‖ ^ 2 / 2 := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (a := 0) (b := 1) (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (f := fun r : ℝ => ((1 - r : ℝ) : ℂ) • (scalarWave (r * u) z * z ^ 2))
    (g := fun r : ℝ => (1 - r) * ‖z‖ ^ 2)
    (Filter.Eventually.of_forall (fun r hr => by
      rw [norm_smul, norm_mul, norm_pow, scalarWave_norm_of_im_zero hz,
        one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hr.2)]))
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
  change ‖∫ r in (0 : ℝ)..1,
    ((1 - r : ℝ) : ℂ) • (scalarWave (r * u) z * z ^ 2)‖ ≤ _
  convert hi using 1
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
      (g := fun x : ℝ => x) intervalIntegrable_const
      (continuous_id.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem scalarWave_cfc {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (u : ℝ) :
    cfc (scalarWave u) A = operatorWave A u := by
  let : IsStarNormal A := hA.isStarNormal
  unfold scalarWave
  rw [show (fun z : ℂ => Complex.exp ((u : ℂ) * Complex.I * z)) =
      (fun z : ℂ => Complex.exp (((u : ℂ) * Complex.I) • z)) from rfl,
    cfc_comp_smul ((u : ℂ) * Complex.I) Complex.exp A Complex.continuous_exp.continuousOn
      hA.isStarNormal, CFC.complex_exp_eq_normedSpace_exp]
  congr 1
  simp only [← smul_assoc, Complex.real_smul]

section Nontrivial

variable [Nontrivial H]

theorem scalarWaveTaylorSecond_cfc {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (u : ℝ) :
    cfc (scalarWaveTaylorSecond u) A = waveTaylorSecond A u := by
  let : IsStarNormal A := hA.isStarNormal
  have hcont : Continuous (fun p : ℝ × ℂ =>
      ((1 - p.1 : ℝ) : ℂ) • (scalarWave (p.1 * u) p.2 * p.2 ^ 2)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).smul
      ((scalarWave_continuous.comp
        ((continuous_fst.mul continuous_const).prodMk continuous_snd)).mul
          (continuous_snd.pow 2))
  have hb : ∀ᵐ r : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ∀ z ∈ spectrum ℂ A,
        ‖((1 - r : ℝ) : ℂ) • (scalarWave (r * u) z * z ^ 2)‖ ≤
          |1 - r| * ‖A‖ ^ 2 := by
    exact Filter.Eventually.of_forall fun r z hz => by
      rw [norm_smul, norm_mul, norm_pow,
        scalarWave_norm_of_im_zero (hA.im_eq_zero_of_mem_spectrum hz), one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact spectrum.norm_le_norm_of_mem hz
  have hi : IntegrableOn (fun r : ℝ => |1 - r| * ‖A‖ ^ 2) (Ioc (0 : ℝ) 1) volume :=
    (((continuous_const.sub continuous_id).abs.mul continuous_const).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  unfold scalarWaveTaylorSecond waveTaylorSecond
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [cfc_setIntegral measurableSet_Ioc _ _ A hcont.continuousOn hb hi.hasFiniteIntegral
    hA.isStarNormal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun r => by
    dsimp only
    have hc : Continuous (scalarWave (r * u)) :=
      scalarWave_continuous.comp (continuous_const.prodMk continuous_id)
    rw [cfc_smul ((1 - r : ℝ) : ℂ) (fun z => scalarWave (r * u) z * z ^ 2) A
      (hc.mul (continuous_id.pow 2)).continuousOn,
      cfc_mul (scalarWave (r * u)) (fun z : ℂ => z ^ 2) A hc.continuousOn
        (continuous_id.pow 2).continuousOn,
      scalarWave_cfc hA, cfc_pow_id A 2 hA.isStarNormal]

theorem operatorFourierTest_eq_cfc_nontrivial {w : ℝ → ℂ} (hw : Integrable w)
    (hwc : Continuous w) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    operatorFourierTest w A = cfc (scalarFourierTest w) A := by
  let : IsStarNormal A := hA.isStarNormal
  have hcont : Continuous (fun p : ℝ × ℂ => w p.1 • scalarWaveTaylorSecond p.1 p.2) :=
    (hwc.comp continuous_fst).smul scalarWaveTaylorSecond_continuous
  have hb : ∀ᵐ u : ℝ, ∀ z ∈ spectrum ℂ A,
      ‖w u • scalarWaveTaylorSecond u z‖ ≤ ‖w u‖ * (‖A‖ ^ 2 / 2) :=
    Filter.Eventually.of_forall fun u z hz => by
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (scalarWaveTaylorSecond_norm_le (hA.im_eq_zero_of_mem_spectrum hz) u).trans
      gcongr
      exact spectrum.norm_le_norm_of_mem hz
  unfold operatorFourierTest scalarFourierTest
  rw [cfc_integral _ _ A hcont.continuousOn hb (hw.norm.mul_const _).hasFiniteIntegral
    hA.isStarNormal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [cfc_smul (w u) (scalarWaveTaylorSecond u) A
      (scalarWaveTaylorSecond_continuous.comp (continuous_const.prodMk continuous_id)).continuousOn,
      scalarWaveTaylorSecond_cfc hA]

end Nontrivial

theorem operatorFourierTest_eq_cfc {w : ℝ → ℂ} (hw : Integrable w) (hwc : Continuous w)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    operatorFourierTest w A = cfc (scalarFourierTest w) A := by
  by_cases hH : Subsingleton H
  · let := hH
    exact Subsingleton.elim _ _
  · let : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    exact operatorFourierTest_eq_cfc_nontrivial hw hwc hA

variable [SeparableSpace H]

theorem scalarFourierTest_cfc_remainder_isTraceClass {w : ℝ → ℂ} (hw : Integrable w)
    (hwc : Continuous w) {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hSAE : IsSelfAdjoint E) (hE : IsHilbertSchmidt E) :
    IsTraceClass (cfc (scalarFourierTest w) (A + E) - cfc (scalarFourierTest w) A -
      operatorFourierLinear w A E) := by
  rw [← operatorFourierTest_eq_cfc hw hwc (hA.add hSAE),
    ← operatorFourierTest_eq_cfc hw hwc hA]
  exact operatorFourierTest_remainder_isTraceClass hw hA hSAE hE

theorem scalarFourierTest_cfc_remainder_traceNorm_le {w : ℝ → ℂ} (hw : Integrable w)
    (hwc : Continuous w) {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hSAE : IsSelfAdjoint E) (hE : IsHilbertSchmidt E) :
    traceNorm (cfc (scalarFourierTest w) (A + E) - cfc (scalarFourierTest w) A -
      operatorFourierLinear w A E) ≤ (∫ u, ‖w u‖) * (hilbertSchmidtSq E).toReal / 2 := by
  rw [← operatorFourierTest_eq_cfc hw hwc (hA.add hSAE),
    ← operatorFourierTest_eq_cfc hw hwc hA]
  exact operatorFourierTest_remainder_traceNorm_le hw hA hSAE hE

end HighDimensionalNeumannPolya
