module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import HighDimensionalNeumannPolya.QuantitativeSmoothFourier

/-!
The finite Taylor polynomial in the imaginary coordinate of a smooth
density. The real Frechet derivative satisfies the exact cancellation
identity used in the almost-analytic extension.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

def antiHolomorphicDerivative (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.I * fderiv ℝ f z 1 - fderiv ℝ f z Complex.I

def almostAnalyticTaylorTerm (f : ℝ → ℂ) (a : ℕ) (z : ℂ) : ℂ :=
  (a.factorial : ℂ)⁻¹ * (Complex.I * z.im) ^ a * iteratedDeriv a f z.re

def almostAnalyticTaylor (f : ℝ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ a ∈ Finset.range (N + 1), almostAnalyticTaylorTerm f a z

theorem almostAnalyticTaylorTerm_contDiff {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (a : ℕ) :
    ContDiff ℝ ∞ (almostAnalyticTaylorTerm f a) := by
  have hd := smooth_iteratedDeriv hf a
  have hi : ContDiff ℝ ∞ (fun z : ℂ => (z.im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff
  have hp : ContDiff ℝ ∞ (fun z : ℂ => Complex.I * z.im) :=
    contDiff_const.mul hi
  unfold almostAnalyticTaylorTerm
  exact (contDiff_const.mul (hp.pow a)).mul (hd.comp Complex.reCLM.contDiff)

theorem almostAnalyticTaylor_contDiff {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (N : ℕ) :
    ContDiff ℝ ∞ (almostAnalyticTaylor f N) :=
  ContDiff.sum fun a _ => almostAnalyticTaylorTerm_contDiff hf a

theorem almostAnalyticTaylorTerm_fderiv {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (a : ℕ) (z : ℂ) :
    fderiv ℝ (almostAnalyticTaylorTerm f a) z 1 =
      (a.factorial : ℂ)⁻¹ * (Complex.I * z.im) ^ a * iteratedDeriv (a + 1) f z.re ∧
    fderiv ℝ (almostAnalyticTaylorTerm f a) z Complex.I =
      (a.factorial : ℂ)⁻¹ * (a : ℂ) * (Complex.I * z.im) ^ (a - 1) *
        Complex.I * iteratedDeriv a f z.re := by
  have hd : HasDerivAt (iteratedDeriv a f) (iteratedDeriv (a + 1) f z.re) z.re := by
    rw [iteratedDeriv_succ]
    exact ((smooth_iteratedDeriv hf a).differentiable (by norm_num) z.re).hasDerivAt
  have hr := hd.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
  have hu := (Complex.ofRealCLM.hasFDerivAt.comp z
    Complex.imCLM.hasFDerivAt).const_mul Complex.I
  have h := ((hu.pow a).const_mul (a.factorial : ℂ)⁻¹).mul hr
  change HasFDerivAt (almostAnalyticTaylorTerm f a) _ z at h
  rw [h.fderiv]
  constructor
  · simp [smul_eq_mul, nsmul_eq_mul]
  · simp [smul_eq_mul, nsmul_eq_mul]
    ring

theorem almostAnalyticTaylor_zero (f : ℝ → ℂ) (z : ℂ) :
    almostAnalyticTaylor f 0 z = f z.re := by
  simp [almostAnalyticTaylor, almostAnalyticTaylorTerm]

theorem almostAnalyticTaylor_succ (f : ℝ → ℂ) (N : ℕ) (z : ℂ) :
    almostAnalyticTaylor f (N + 1) z =
      almostAnalyticTaylor f N z + almostAnalyticTaylorTerm f (N + 1) z := by
  exact Finset.sum_range_succ _ _

theorem antiHolomorphicDerivative_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    antiHolomorphicDerivative (fun w => f w + g w) z =
      antiHolomorphicDerivative f z + antiHolomorphicDerivative g z := by
  simp only [antiHolomorphicDerivative, fderiv_fun_add hf hg,
    add_apply]
  ring

theorem almostAnalyticTaylor_antiHolomorphicDerivative {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (N : ℕ) (z : ℂ) :
    antiHolomorphicDerivative (almostAnalyticTaylor f N) z =
      Complex.I * (N.factorial : ℂ)⁻¹ * (Complex.I * z.im) ^ N *
        iteratedDeriv (N + 1) f z.re := by
  induction N with
  | zero =>
    have he : almostAnalyticTaylor f 0 = fun w => f w.re :=
      funext (almostAnalyticTaylor_zero f)
    have h := almostAnalyticTaylorTerm_fderiv hf 0 z
    have ht : almostAnalyticTaylorTerm f 0 = fun w => f w.re := by
      funext w
      simp [almostAnalyticTaylorTerm]
    rw [he, ← ht, antiHolomorphicDerivative, h.1, h.2]
    simp
  | succ N ih =>
    have he : almostAnalyticTaylor f (N + 1) =
        fun w => almostAnalyticTaylor f N w + almostAnalyticTaylorTerm f (N + 1) w :=
      funext (almostAnalyticTaylor_succ f N)
    rw [he, antiHolomorphicDerivative_add
      ((almostAnalyticTaylor_contDiff hf N).differentiable (by norm_num) z)
      ((almostAnalyticTaylorTerm_contDiff hf (N + 1)).differentiable (by norm_num) z), ih]
    have h := almostAnalyticTaylorTerm_fderiv hf (N + 1) z
    rw [antiHolomorphicDerivative, h.1, h.2, Nat.add_sub_cancel, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hN : (N : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero N)
    have hfac : (N.factorial : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_ne_zero N)
    field_simp; ring

end HighDimensionalNeumannPolya
