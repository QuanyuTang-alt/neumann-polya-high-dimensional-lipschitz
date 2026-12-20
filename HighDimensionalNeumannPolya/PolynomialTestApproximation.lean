module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
Polynomial approximation of a smooth scalar test with its value and
first derivative prescribed at zero. Approximate the second derivative,
then take two polynomial primitives. The estimates retain all three
orders required on the common bounded spectral interval.
-/

@[expose] public noncomputable section

open Set
open scoped Polynomial ContDiff

namespace HighDimensionalNeumannPolya

theorem exists_polynomial_primitive_zero (p : ℝ[X]) :
    ∃ q : ℝ[X], q.derivative = p ∧ q.eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨q, hq, hq₀⟩ := hp
    obtain ⟨s, hs, hs₀⟩ := hr
    exact ⟨q + s, by rw [Polynomial.derivative_add, hq, hs],
      by rw [Polynomial.eval_add, hq₀, hs₀, add_zero]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / (n + 1)), ?_, ?_⟩
    · rw [Polynomial.derivative_monomial]
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      congr 1
      field_simp
    · rw [Polynomial.eval_monomial, zero_pow (by omega), mul_zero]

theorem exists_polynomial_second_primitive_zero (p : ℝ[X]) :
    ∃ q : ℝ[X], q.derivative.derivative = p ∧
      q.eval 0 = 0 ∧ q.derivative.eval 0 = 0 := by
  obtain ⟨r, hr, hr₀⟩ := exists_polynomial_primitive_zero p
  obtain ⟨q, hq, hq₀⟩ := exists_polynomial_primitive_zero r
  exact ⟨q, by rw [hq, hr], hq₀, by rw [hq, hr₀]⟩

theorem exists_polynomial_C1_approximation {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ q : ℝ[X], q.eval 0 = f 0 ∧
      ∀ x ∈ Icc (-M) M,
        |q.eval x - f x| ≤ ε ∧ |q.derivative.eval x - deriv f x| ≤ ε := by
  let η := ε / (1 + M)
  have hden : 0 < 1 + M := by positivity
  have hη : 0 < η := div_pos hε hden
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M (deriv f)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.continuousOn η hη
  obtain ⟨r, hr, hr₀⟩ := exists_polynomial_primitive_zero p
  let q := r + Polynomial.C (f 0)
  have hq : q.derivative = p := by
    rw [Polynomial.derivative_add, Polynomial.derivative_C, hr, add_zero]
  have hq₀ : q.eval 0 = f 0 := by
    rw [Polynomial.eval_add, Polynomial.eval_C, hr₀, zero_add]
  have hηbound : η ≤ ε := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hε.le, hM]
  have hηM : η * M ≤ ε := by
    change ε / (1 + M) * M ≤ ε
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hε.le]
  refine ⟨q, hq₀, ?_⟩
  intro x hx
  have h := (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
    (f := fun y => q.eval y - f y) (C := η)
    (fun y _ => q.differentiableAt.sub (hf.differentiable (by norm_num) y))
    (fun y hy => by
      change ‖deriv ((fun y => q.eval y) - f) y‖ ≤ η
      rw [deriv_sub q.differentiableAt (hf.differentiable (by norm_num) y),
        Polynomial.deriv, Real.norm_eq_abs, hq]
      exact (hp y hy).le) (show (0 : ℝ) ∈ Icc (-M) M from
        ⟨neg_nonpos.mpr hM, hM⟩) hx
  have hvalue : |q.eval x - f x| ≤ η * |x| := by
    simpa only [hq₀, sub_self, sub_zero, Real.norm_eq_abs] using h
  exact ⟨hvalue.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr hx) hη.le).trans hηM),
    (by rw [hq]; exact (hp x hx).le.trans hηbound)⟩

theorem exists_polynomial_C1_approximation_on {f : ℝ → ℝ} {a b ε : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hf' : ContinuousOn (deriv f) (Icc a b)) (hε : 0 < ε) :
    ∃ q : ℝ[X], q.eval a = f a ∧
      ∀ x ∈ Icc a b,
        |q.eval x - f x| ≤ ε ∧ |q.derivative.eval x - deriv f x| ≤ ε := by
  let η := ε / (1 + (b - a))
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hden : 0 < 1 + (b - a) := by positivity
  have hη : 0 < η := div_pos hε hden
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b (deriv f) hf' η hη
  obtain ⟨r, hr, _⟩ := exists_polynomial_primitive_zero p
  let q := r + Polynomial.C (f a - r.eval a)
  have hq : q.derivative = p := by
    rw [Polynomial.derivative_add, Polynomial.derivative_C, hr, add_zero]
  have hqa : q.eval a = f a := by
    rw [Polynomial.eval_add, Polynomial.eval_C]
    ring
  have hηbound : η ≤ ε := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hε.le, hba]
  have hηba : η * (b - a) ≤ ε := by
    change ε / (1 + (b - a)) * (b - a) ≤ ε
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hε.le]
  refine ⟨q, hqa, ?_⟩
  intro x hx
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (f := fun y => q.eval y - f y) (C := η)
    (fun y hy => q.differentiableAt.sub (hf y hy))
    (fun y hy => by
      change ‖deriv ((fun y => q.eval y) - f) y‖ ≤ η
      rw [deriv_sub q.differentiableAt (hf y hy), Polynomial.deriv, Real.norm_eq_abs, hq]
      exact (hp y hy).le) (left_mem_Icc.mpr hab) hx
  have hvalue : |q.eval x - f x| ≤ η * |x - a| := by
    simpa only [hqa, sub_self, sub_zero, Real.norm_eq_abs] using h
  have hxa : |x - a| ≤ b - a := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact sub_le_sub_right hx.2 a
  exact ⟨hvalue.trans ((mul_le_mul_of_nonneg_left hxa hη.le).trans hηba),
    (by rw [hq]; exact (hp x hx).le.trans hηbound)⟩

theorem polynomial_second_derivative_error_bounds {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : f 0 = 0) (hf'₀ : deriv f 0 = 0)
    (q : ℝ[X]) (hq₀ : q.eval 0 = 0) (hq'₀ : q.derivative.eval 0 = 0)
    {M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η)
    (happrox : ∀ x ∈ Icc (-M) M,
      |q.derivative.derivative.eval x - deriv (deriv f) x| ≤ η) :
    ∀ x ∈ Icc (-M) M,
      |q.derivative.eval x - deriv f x| ≤ η * |x| ∧
      |q.eval x - f x| ≤ η * M * |x| := by
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  have hzero : (0 : ℝ) ∈ Icc (-M) M := ⟨neg_nonpos.mpr hM, hM⟩
  have hfirst (x : ℝ) (hx : x ∈ Icc (-M) M) :
      |q.derivative.eval x - deriv f x| ≤ η * |x| := by
    have h := (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
      (f := fun y => q.derivative.eval y - deriv f y)
      (C := η)
      (fun y _ => q.derivative.differentiableAt.sub
        (hdf.differentiable (by norm_num) y))
      (fun y hy => by
        change ‖deriv ((fun y => q.derivative.eval y) - deriv f) y‖ ≤ η
        rw [deriv_sub q.derivative.differentiableAt
          (hdf.differentiable (by norm_num) y), Polynomial.deriv, Real.norm_eq_abs]
        exact happrox y hy) hzero hx
    simpa only [hq'₀, hf'₀, sub_self, sub_zero, Real.norm_eq_abs] using h
  intro x hx
  refine ⟨hfirst x hx, ?_⟩
  have h := (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
    (f := fun y => q.eval y - f y)
    (C := η * M)
    (fun y _ => q.differentiableAt.sub (hf.differentiable (by norm_num) y))
    (fun y hy => by
      change ‖deriv ((fun y => q.eval y) - f) y‖ ≤ η * M
      rw [deriv_sub q.differentiableAt (hf.differentiable (by norm_num) y),
        Polynomial.deriv, Real.norm_eq_abs]
      exact (hfirst y hy).trans
        (mul_le_mul_of_nonneg_left (abs_le.mpr hy) hη)) hzero hx
  simpa only [hq₀, hf₀, sub_self, sub_zero, Real.norm_eq_abs] using h

theorem exists_polynomial_C2_approximation_zero {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : f 0 = 0) (hf'₀ : deriv f 0 = 0)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ q : ℝ[X], q.eval 0 = 0 ∧ q.derivative.eval 0 = 0 ∧
      ∀ x ∈ Icc (-M) M,
        |q.eval x - f x| ≤ ε ∧
        |q.derivative.eval x - deriv f x| ≤ ε ∧
        |q.derivative.derivative.eval x - deriv (deriv f) x| ≤ ε := by
  let η := ε / (1 + M + M ^ 2)
  have hden : 0 < 1 + M + M ^ 2 := by positivity
  have hη : 0 < η := div_pos hε hden
  have hf'' := (contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp hf).2).2
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M
    (deriv (deriv f)) hf''.continuous.continuousOn η hη
  obtain ⟨q, hq, hq₀, hq'₀⟩ := exists_polynomial_second_primitive_zero p
  have happrox (x : ℝ) (hx : x ∈ Icc (-M) M) :
      |q.derivative.derivative.eval x - deriv (deriv f) x| ≤ η := by
    rw [hq]
    exact (hp x hx).le
  have hηbound : η ≤ ε := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hM, sq_nonneg M, hε.le]
  have hηM : η * M ≤ ε := by
    change ε / (1 + M + M ^ 2) * M ≤ ε
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [sq_nonneg M, hε.le]
  have hηM₂ : η * M * M ≤ ε := by
    change ε / (1 + M + M ^ 2) * M * M ≤ ε
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hM, hε.le]
  refine ⟨q, hq₀, hq'₀, ?_⟩
  intro x hx
  obtain ⟨hfirst, hvalue⟩ := polynomial_second_derivative_error_bounds
    hf hf₀ hf'₀ q hq₀ hq'₀ hM hη.le happrox x hx
  have hxM : |x| ≤ M := abs_le.mpr hx
  exact ⟨hvalue.trans ((mul_le_mul_of_nonneg_left hxM
      (mul_nonneg hη.le hM)).trans hηM₂),
    hfirst.trans ((mul_le_mul_of_nonneg_left hxM hη.le).trans hηM),
    (happrox x hx).trans hηbound⟩

end HighDimensionalNeumannPolya
