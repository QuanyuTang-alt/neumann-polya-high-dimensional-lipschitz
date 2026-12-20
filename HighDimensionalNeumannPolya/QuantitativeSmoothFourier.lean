module

public import HighDimensionalNeumannPolya.ProjectionCornerTrace
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
Quantitative Fourier control of smooth compactly supported tests.
The trace constant is the actual Fourier L1 norm, bounded using the
second and fourth scalar derivatives. No C2 bound is substituted for it.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped FourierTransform ContDiff

namespace HighDimensionalNeumannPolya

theorem smooth_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem compactSupport_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F}
    (hcomp : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hcomp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

theorem angularFourierTransform_eq_fourier (f : ℝ → ℂ) (u : ℝ) :
    angularFourierTransform f u = 𝓕 f ((2 * Real.pi)⁻¹ * u) := by
  rw [Real.fourier_real_eq_integral_exp_smul, angularFourierTransform]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    field_simp

theorem angularFourierTransform_norm_integral (f : ℝ → ℂ) :
    (∫ u : ℝ, ‖angularFourierTransform f u‖) =
      (2 * Real.pi) * ∫ u : ℝ, ‖𝓕 f u‖ := by
  simp_rw [angularFourierTransform_eq_fourier]
  change (∫ u : ℝ, (fun v : ℝ => ‖𝓕 f v‖) ((2 * Real.pi)⁻¹ * u)) = _
  rw [Measure.integral_comp_mul_left (fun v : ℝ => ‖𝓕 f v‖) (2 * Real.pi)⁻¹]
  simp only [inv_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi), smul_eq_mul]

theorem smoothTraceFourierConstant_eq (f : ℝ → ℂ) :
    smoothTraceFourierConstant f = ∫ u : ℝ, ‖𝓕 (deriv (deriv f)) u‖ := by
  rw [smoothTraceFourierConstant, angularFourierTransform_norm_integral,
    ← mul_assoc, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]

theorem compactSmooth_fourier_norm_integral_le {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport f) :
    (∫ u : ℝ, ‖𝓕 f u‖) ≤
      Real.pi * ((∫ x : ℝ, ‖f x‖) +
        (4 * Real.pi ^ 2)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv 2 f x‖) := by
  have hi : Integrable (fun u : ℝ => 𝓕 f u) :=
    (𝓕 (hcomp.toSchwartzMap hf) : SchwartzMap ℝ ℂ).integrable
  have hdi (k : ℕ) : Integrable (iteratedDeriv k f) :=
    (smooth_iteratedDeriv hf k).continuous.integrable_of_hasCompactSupport
      (compactSupport_iteratedDeriv hcomp k)
  let A := (∫ x : ℝ, ‖f x‖) +
    (4 * Real.pi ^ 2)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv 2 f x‖
  have hp (u : ℝ) : ‖𝓕 f u‖ ≤ A * (1 + u ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)).mpr
    rw [mul_comm]
    exact Real.one_add_sq_mul_norm_fourier_le (hf.of_le (by simp))
      (fun k _ => hdi k) u
  calc
    _ ≤ ∫ u : ℝ, A * (1 + u ^ 2)⁻¹ :=
      integral_mono hi.norm (integrable_inv_one_add_sq.const_mul A) hp
    _ = Real.pi * A := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]

theorem smoothTraceFourierConstant_le_derivative_integrals {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) :
    smoothTraceFourierConstant f ≤
      Real.pi * ((∫ x : ℝ, ‖iteratedDeriv 2 f x‖) +
        (4 * Real.pi ^ 2)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv 4 f x‖) := by
  rw [smoothTraceFourierConstant_eq]
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  have h := compactSmooth_fourier_norm_integral_le
    (contDiff_infty_iff_deriv.mp hdf).2 hcomp.deriv
  simpa only [iteratedDeriv_succ', iteratedDeriv_one, iteratedDeriv_zero] using h

end HighDimensionalNeumannPolya
