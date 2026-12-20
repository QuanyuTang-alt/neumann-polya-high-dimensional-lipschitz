module

public import HighDimensionalNeumannPolya.ComplexSourceControl

/-!
The literal scalar relative resolvent. A positive imaginary part of
the continued denominator controls every real scalar numerator. The
directional derivative below is with respect to real physical momentum.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def scalarRelativeMultiplier (Λ : ℝ) (ν : Point d → ℂ) (y : Point d) : ℂ :=
  (1 - (Λ : ℂ)⁻¹ * ν y)⁻¹

theorem complex_sub_real_ne_zero {q : ℂ} {n c : ℝ}
    (hc : 0 < c) (him : c ≤ q.im) : q - (n : ℂ) ≠ 0 := by
  intro he
  have h := congrArg Complex.im he
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at h
  linarith

theorem complex_scalar_relative_eq {q : ℂ} (hq : q ≠ 0) (n : ℝ) :
    (1 - (n : ℂ) / q)⁻¹ = q / (q - (n : ℂ)) := by
  rw [show 1 - (n : ℂ) / q = (q - (n : ℂ)) / q by field_simp]
  rw [inv_div]

theorem complex_scalar_relative_denominator_ne_zero {q : ℂ} {n c : ℝ}
    (hc : 0 < c) (him : c ≤ q.im) :
    1 - (n : ℂ) / q ≠ 0 := by
  have hq := complex_sub_real_ne_zero hc him (n := 0)
  simp only [Complex.ofReal_zero, sub_zero] at hq
  rw [show 1 - (n : ℂ) / q = (q - (n : ℂ)) / q by field_simp]
  exact div_ne_zero (complex_sub_real_ne_zero hc him) hq

theorem complex_scalar_relative_norm_le {q : ℂ} {n c : ℝ}
    (hc : 0 < c) (him : c ≤ q.im) :
    ‖(1 - (n : ℂ) / q)⁻¹‖ ≤ ‖q‖ / c := by
  have hq := complex_sub_real_ne_zero hc him (n := 0)
  simp only [Complex.ofReal_zero, sub_zero] at hq
  have hn : c ≤ ‖q - (n : ℂ)‖ := by
    have h := Complex.im_le_norm (q - (n : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    exact him.trans h
  rw [complex_scalar_relative_eq hq, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg q) hc hn

theorem scalarRelativeMultiplier_one {Λ : ℝ} {ν : Point d → ℂ}
    {y : Point d} (hν : ν y = 0) : scalarRelativeMultiplier Λ ν y = 1 := by
  simp only [scalarRelativeMultiplier, hν, mul_zero, sub_zero, inv_one]

theorem scalarRelativeMultiplier_sub_one {Λ : ℝ} {ν : Point d → ℂ}
    {y : Point d} (hn : 1 - (Λ : ℂ)⁻¹ * ν y ≠ 0) :
    scalarRelativeMultiplier Λ ν y - 1 =
      (Λ : ℂ)⁻¹ * ν y * scalarRelativeMultiplier Λ ν y := by
  unfold scalarRelativeMultiplier
  calc
    _ = (1 - (1 - (Λ : ℂ)⁻¹ * ν y)) * (1 - (Λ : ℂ)⁻¹ * ν y)⁻¹ := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ hn]
    _ = _ := by ring

theorem scalarRelativeMultiplier_sub_one_supported {ε : ℝ≥0} {t Λ : ℝ}
    {ν : Point d → ℂ} (hν : ComplexPhysicalSourceSupported ε t ν) :
    ComplexPhysicalSourceSupported ε t (fun y => scalarRelativeMultiplier Λ ν y - 1) := by
  intro y hy
  change scalarRelativeMultiplier Λ ν y - 1 = 0
  rw [scalarRelativeMultiplier_one (hν y hy), sub_self]

theorem scalarRelativeMultiplier_sub_one_bandSupported {s : Finset (Fin d)} {Λ : ℝ}
    {ν : Point d → ℂ} (hν : ComplexPhysicalBandSupported s ν) :
    ComplexPhysicalBandSupported s (fun y => scalarRelativeMultiplier Λ ν y - 1) := by
  intro y hy
  change scalarRelativeMultiplier Λ ν y - 1 = 0
  rw [scalarRelativeMultiplier_one (hν y hy), sub_self]

theorem differentiable_scalarRelativeMultiplier {Λ : ℝ} {ν : Point d → ℂ}
    (hν : Differentiable ℝ ν) (hn : ∀ y, 1 - (Λ : ℂ)⁻¹ * ν y ≠ 0) :
    Differentiable ℝ (scalarRelativeMultiplier Λ ν) :=
  (differentiable_const (1 : ℂ) |>.sub
    ((differentiable_const (Λ : ℂ)⁻¹).mul hν)).inv hn

theorem contDiff_scalarRelativeMultiplier {Λ : ℝ} {ν : Point d → ℂ}
    {k : ℕ∞} (hν : ContDiff ℝ k ν) (hn : ∀ y, 1 - (Λ : ℂ)⁻¹ * ν y ≠ 0) :
    ContDiff ℝ k (scalarRelativeMultiplier Λ ν) :=
  (contDiff_const.sub (contDiff_const.mul hν)).inv hn

theorem scalarRelativeMultiplier_fderiv_apply {Λ : ℝ} {ν : Point d → ℂ}
    (hν : Differentiable ℝ ν) {y : Point d}
    (hn : 1 - (Λ : ℂ)⁻¹ * ν y ≠ 0) (e : Point d) :
    fderiv ℝ (scalarRelativeMultiplier Λ ν) y e =
      scalarRelativeMultiplier Λ ν y ^ 2 * (Λ : ℂ)⁻¹ * fderiv ℝ ν y e := by
  have h := (hasFDerivAt_inv' (𝕜 := ℝ) hn).comp y
    ((hasFDerivAt_const (1 : ℂ) y).sub
      ((hasFDerivAt_const (Λ : ℂ)⁻¹ y).mul (hν y).hasFDerivAt))
  change HasFDerivAt (scalarRelativeMultiplier Λ ν) _ y at h
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, add_apply, smul_apply,
    zero_apply, smul_eq_mul, mul_zero, add_zero, zero_sub, scalarRelativeMultiplier]
  ring

theorem complexSourcePolynomialControl_scalarRelative
    {ε : ℝ≥0} {t Λ Λ₀ C A : ℝ} {N M : ℕ} {ν : Point d → ℂ}
    (hν : Differentiable ℝ ν) (hn : ∀ y, 1 - (Λ : ℂ)⁻¹ * ν y ≠ 0)
    (hc : ComplexSourcePolynomialControl ε t N C ν)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ)
    (hv : ∀ e : Point d, ‖e‖ = 1 → ∀ ξ : Point d,
      -1 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ →
        ‖scalarRelativeMultiplier Λ ν (physicalMomentum ξ)‖ ≤
          A * sourcePolynomialBase ε t e ξ ^ M) :
    ComplexSourcePolynomialControl ε t (2 * M + N)
      (A + A ^ 2 * Λ₀⁻¹ * C) (scalarRelativeMultiplier Λ ν) := by
  intro e he ξ hx
  let B := sourcePolynomialBase ε t e ξ
  have hB : 1 ≤ B := sourcePolynomialBase_one_le ε t e ξ
  have hB0 : 0 ≤ B := sourcePolynomialBase_nonneg ε t e ξ
  have hpow : B ^ M ≤ B ^ (2 * M + N) :=
    pow_le_pow_right₀ hB (by omega)
  have hΛp : 0 < Λ := hΛ₀.trans_le hΛ
  have hinv : ‖(Λ : ℂ)⁻¹‖ ≤ Λ₀⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛp]
    exact inv_anti₀ hΛ₀ hΛ
  have hcoef : 0 ≤ A ^ 2 * Λ₀⁻¹ * C := by positivity
  constructor
  · exact (hv e he ξ hx).trans ((mul_le_mul_of_nonneg_left hpow hA).trans
      (by nlinarith only [mul_nonneg hcoef (pow_nonneg hB0 (2 * M + N))]))
  · rw [scalarRelativeMultiplier_fderiv_apply hν (hn _) e,
      norm_mul, norm_mul, norm_pow]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hv e he ξ hx) 2
    have hmul := mul_le_mul hsq hinv (norm_nonneg _) (by positivity : 0 ≤ (A * B ^ M) ^ 2)
    have hall := mul_le_mul hmul (hc e he ξ hx).2 (norm_nonneg _)
      (by positivity : 0 ≤ (A * B ^ M) ^ 2 * Λ₀⁻¹)
    calc
      _ ≤ (A * B ^ M) ^ 2 * Λ₀⁻¹ * (C * B ^ N) := hall
      _ = A ^ 2 * Λ₀⁻¹ * C * B ^ (2 * M + N) := by
        rw [pow_add, pow_mul]
        ring
      _ ≤ (A + A ^ 2 * Λ₀⁻¹ * C) * sourcePolynomialBase ε t e ξ ^ (2 * M + N) := by
        nlinarith only [mul_nonneg hA (pow_nonneg hB0 (2 * M + N))]

end HighDimensionalNeumannPolya
