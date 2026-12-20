module

public import HighDimensionalNeumannPolya.GaussianExponential
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
The fourth moment of a standard real Gaussian, with the integrability
needed for the variance of its square. The moment is computed by four
explicit derivatives of the genuine moment-generating function.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace HighDimensionalNeumannPolya

theorem integrable_gaussianReal_pow (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (by simp) n

theorem integral_gaussianReal_sq :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h

theorem integral_gaussianReal_fourth :
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) = 3 := by
  have h₀ : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t => t * Real.exp (t ^ 2 / 2) := by
    funext t
    have h := ((hasDerivAt_id t).pow 2 |>.div_const 2).exp
    dsimp only [Pi.pow_apply, id_eq] at h
    convert h.deriv using 1
    ring
  have h₁ : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) =
      fun t => (t ^ 2 + 1) * Real.exp (t ^ 2 / 2) := by
    funext t
    have h := (hasDerivAt_id t).mul
      ((hasDerivAt_id t).pow 2 |>.div_const 2).exp
    dsimp only [Pi.pow_apply, Pi.mul_apply, id_eq] at h
    change HasDerivAt (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) _ t at h
    convert h.deriv using 1
    ring
  have h₂ : deriv (fun t : ℝ => (t ^ 2 + 1) * Real.exp (t ^ 2 / 2)) =
      fun t => (t ^ 3 + 3 * t) * Real.exp (t ^ 2 / 2) := by
    funext t
    have h := ((hasDerivAt_id t).pow 2 |>.add_const 1).mul
      ((hasDerivAt_id t).pow 2 |>.div_const 2).exp
    dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, id_eq] at h
    convert h.deriv using 1
    ring
  have h₃ : deriv (fun t : ℝ => (t ^ 3 + 3 * t) * Real.exp (t ^ 2 / 2)) =
      fun t => (t ^ 4 + 6 * t ^ 2 + 3) * Real.exp (t ^ 2 / 2) := by
    funext t
    have h := ((hasDerivAt_id t).pow 3 |>.add
      ((hasDerivAt_id t).const_mul 3)).mul
      ((hasDerivAt_id t).pow 2 |>.div_const 2).exp
    dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, id_eq] at h
    change HasDerivAt (fun t : ℝ => (t ^ 3 + 3 * t) * Real.exp (t ^ 2 / 2)) _ t at h
    convert h.deriv using 1
    ring
  change (∫ x : ℝ, ((fun x : ℝ => x) ^ 4) x ∂gaussianReal 0 1) = 3
  rw [← iteratedDeriv_mgf_zero (by simp), mgf_fun_id_gaussianReal]
  simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]
  rw [iteratedDeriv_succ', h₀, iteratedDeriv_succ', h₁,
    iteratedDeriv_succ', h₂, iteratedDeriv_one, h₃]
  norm_num

theorem memLp_gaussianReal_square :
    MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  simpa only [← pow_mul] using integrable_gaussianReal_pow 4

theorem variance_gaussianReal_square :
    variance (fun x : ℝ => x ^ 2) (gaussianReal 0 1) = 2 := by
  rw [variance_eq_sub memLp_gaussianReal_square]
  change (∫ x : ℝ, (x ^ 2) ^ 2 ∂gaussianReal 0 1) -
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) ^ 2 = 2
  rw [integral_gaussianReal_sq]
  simp only [← pow_mul]
  rw [integral_gaussianReal_fourth]
  norm_num

end HighDimensionalNeumannPolya
