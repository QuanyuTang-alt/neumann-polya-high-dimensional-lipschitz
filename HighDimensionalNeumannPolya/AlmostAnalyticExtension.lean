module

public import HighDimensionalNeumannPolya.AlmostAnalyticTaylor
public import HighDimensionalNeumannPolya.CutoffPolynomialFourierApproximation

/-!
The actual cutoff almost-analytic extension of a smooth real density,
including its real Frechet derivative and exact anti-holomorphic
derivative. No extension or cancellation estimate is an assumed datum.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

def almostAnalyticExtension (f : ℝ → ℂ) (χ : ℝ → ℝ) (N : ℕ) (U : ℝ)
    (z : ℂ) : ℂ :=
  (χ (z.im / U) : ℂ) * almostAnalyticTaylor f N z

def realDensityAlmostAnalyticExtension (ρ χ : ℝ → ℝ) (N : ℕ) (U : ℝ)
    (z : ℂ) : ℂ :=
  almostAnalyticExtension (fun s => (ρ s : ℂ)) χ N U z

theorem realDensityAlmostAnalyticExtension_eq {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (χ : ℝ → ℝ) (N : ℕ) (U : ℝ) (s u : ℝ) :
    realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) =
      (χ (u / U) : ℂ) * ∑ a ∈ Finset.range (N + 1),
        (a.factorial : ℂ)⁻¹ * (Complex.I * u) ^ a * ((iteratedDeriv a ρ s : ℝ) : ℂ) := by
  simp only [realDensityAlmostAnalyticExtension, almostAnalyticExtension,
    almostAnalyticTaylor, almostAnalyticTaylorTerm, iteratedDeriv_real_to_complex hρ,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add, Complex.add_re,
    Complex.mul_re, mul_zero, sub_zero]

theorem almostAnalyticExtension_contDiff {f : ℝ → ℂ} {χ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ) (N : ℕ) (U : ℝ) :
    ContDiff ℝ ∞ (almostAnalyticExtension f χ N U) := by
  have hc : ContDiff ℝ ∞ (fun z : ℂ => (χ (z.im / U) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hχ.comp (Complex.imCLM.contDiff.div_const U))
  exact hc.mul (almostAnalyticTaylor_contDiff hf N)

theorem antiHolomorphicDerivative_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    antiHolomorphicDerivative (fun w => f w * g w) z =
      f z * antiHolomorphicDerivative g z + g z * antiHolomorphicDerivative f z := by
  simp only [antiHolomorphicDerivative, fderiv_fun_mul hf hg, add_apply, smul_apply,
    smul_eq_mul]
  ring

theorem antiHolomorphicDerivative_im_cutoff {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (U : ℝ) (z : ℂ) :
    antiHolomorphicDerivative (fun w : ℂ => (χ (w.im / U) : ℂ)) z =
      -((deriv χ (z.im / U) / U : ℝ) : ℂ) := by
  have hd : HasDerivAt (fun u : ℝ => χ (u / U))
      (deriv χ (z.im / U) / U) z.im := by
    simpa only [Function.comp_def, id_eq, one_div, div_eq_mul_inv, one_mul] using
      ((hχ.differentiable (by norm_num) _).hasDerivAt).comp z.im
        ((hasDerivAt_id z.im).div_const U)
  have h := hd.ofReal_comp.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt
  change HasFDerivAt (fun w : ℂ => (χ (w.im / U) : ℂ)) _ z at h
  rw [antiHolomorphicDerivative, h.fderiv]
  simp

theorem almostAnalyticExtension_antiHolomorphicDerivative
    {f : ℝ → ℂ} {χ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ) (N : ℕ) (U : ℝ) (z : ℂ) :
    antiHolomorphicDerivative (almostAnalyticExtension f χ N U) z =
      (χ (z.im / U) : ℂ) *
        (Complex.I * (N.factorial : ℂ)⁻¹ * (Complex.I * z.im) ^ N *
          iteratedDeriv (N + 1) f z.re) -
      ((deriv χ (z.im / U) / U : ℝ) : ℂ) * almostAnalyticTaylor f N z := by
  have hc : ContDiff ℝ ∞ (fun w : ℂ => (χ (w.im / U) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hχ.comp (Complex.imCLM.contDiff.div_const U))
  change antiHolomorphicDerivative
    (fun w => (χ (w.im / U) : ℂ) * almostAnalyticTaylor f N w) z = _
  rw [antiHolomorphicDerivative_mul
    (hc.differentiable (by norm_num) z)
    ((almostAnalyticTaylor_contDiff hf N).differentiable (by norm_num) z),
    almostAnalyticTaylor_antiHolomorphicDerivative hf,
    antiHolomorphicDerivative_im_cutoff hχ]
  ring

theorem norm_almostAnalyticTaylorTerm (f : ℝ → ℂ) (a : ℕ) (z : ℂ) :
    ‖almostAnalyticTaylorTerm f a z‖ =
      (a.factorial : ℝ)⁻¹ * |z.im| ^ a * ‖iteratedDeriv a f z.re‖ := by
  simp only [almostAnalyticTaylorTerm, norm_mul, norm_inv, Complex.norm_natCast,
    norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem norm_almostAnalyticTaylor_le (f : ℝ → ℂ) (N : ℕ) (z : ℂ) :
    ‖almostAnalyticTaylor f N z‖ ≤
      ∑ a ∈ Finset.range (N + 1),
        (a.factorial : ℝ)⁻¹ * |z.im| ^ a * ‖iteratedDeriv a f z.re‖ := by
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ =>
    norm_almostAnalyticTaylorTerm _ _ _)

theorem norm_almostAnalyticExtension_antiHolomorphicDerivative_le
    {f : ℝ → ℂ} {χ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ) (N : ℕ) (U : ℝ) (z : ℂ) :
    ‖antiHolomorphicDerivative (almostAnalyticExtension f χ N U) z‖ ≤
      |χ (z.im / U)| * (N.factorial : ℝ)⁻¹ * |z.im| ^ N *
        ‖iteratedDeriv (N + 1) f z.re‖ +
      |deriv χ (z.im / U) / U| * ∑ a ∈ Finset.range (N + 1),
        (a.factorial : ℝ)⁻¹ * |z.im| ^ a * ‖iteratedDeriv a f z.re‖ := by
  rw [almostAnalyticExtension_antiHolomorphicDerivative hf hχ]
  calc
    _ ≤ ‖(χ (z.im / U) : ℂ) *
          (Complex.I * (N.factorial : ℂ)⁻¹ * (Complex.I * z.im) ^ N *
            iteratedDeriv (N + 1) f z.re)‖ +
        ‖((deriv χ (z.im / U) / U : ℝ) : ℂ) * almostAnalyticTaylor f N z‖ :=
      norm_sub_le _ _
    _ ≤ _ := by
      simp only [norm_mul, norm_inv, norm_pow, Complex.norm_I,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, one_mul]
      rw [← mul_assoc, ← mul_assoc]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (norm_almostAnalyticTaylor_le _ _ _) (abs_nonneg _))

end HighDimensionalNeumannPolya
