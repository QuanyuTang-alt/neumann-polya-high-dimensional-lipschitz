module

public import HighDimensionalNeumannPolya.RescaledTestApproximation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
Polynomial approximation in every fixed finite differentiability order.
All jets at zero are preserved. The same polynomial works for every
rescaling above a fixed positive lower bound.
-/

@[expose] public noncomputable section

open Set
open scoped Polynomial ContDiff

namespace HighDimensionalNeumannPolya

theorem exists_polynomial_Cn_approximation (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ q : ℝ[X],
      (∀ k ≤ n, iteratedDeriv k (fun y => q.eval y) 0 = iteratedDeriv k f 0) ∧
      ∀ k ≤ n, ∀ x ∈ Icc (-M) M,
        |iteratedDeriv k (fun y => q.eval y) x - iteratedDeriv k f x| ≤ ε := by
  induction n generalizing f ε with
  | zero =>
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M f
      hf.continuous.continuousOn (ε / 2) (half_pos hε)
    let q := p + Polynomial.C (f 0 - p.eval 0)
    have hq₀ : q.eval 0 = f 0 := by
      simp only [q, Polynomial.eval_add, Polynomial.eval_C]
      ring
    refine ⟨q, ?_, ?_⟩
    · intro k hk
      have hk₀ : k = 0 := by omega
      simpa only [hk₀, iteratedDeriv_zero] using hq₀
    · intro k hk x hx
      have hk₀ : k = 0 := by omega
      simp only [hk₀, iteratedDeriv_zero]
      have hp₀ := (hp 0 (show (0 : ℝ) ∈ Icc (-M) M from
        ⟨neg_nonpos.mpr hM, hM⟩)).le
      calc
        _ = |(p.eval x - f x) - (p.eval 0 - f 0)| := by
          congr 1
          simp only [q, Polynomial.eval_add, Polynomial.eval_C]
          ring
        _ ≤ |p.eval x - f x| + |p.eval 0 - f 0| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            abs_sub_le (p.eval x - f x) 0 (p.eval 0 - f 0)
        _ ≤ ε / 2 + ε / 2 := add_le_add (hp x hx).le hp₀
        _ = ε := by ring
  | succ n ih =>
    let η := ε / (1 + M)
    have hden : 0 < 1 + M := by positivity
    have hη : 0 < η := div_pos hε hden
    obtain ⟨p, hp₀, hp⟩ := ih (contDiff_infty_iff_deriv.mp hf).2 hη
    obtain ⟨r, hr, hr₀⟩ := exists_polynomial_primitive_zero p
    let q := r + Polynomial.C (f 0)
    have hq : q.derivative = p := by
      simp only [q, Polynomial.derivative_add, Polynomial.derivative_C, hr, add_zero]
    have hq₀ : q.eval 0 = f 0 := by
      simp only [q, Polynomial.eval_add, Polynomial.eval_C, hr₀, zero_add]
    have hq' : deriv (fun y => q.eval y) = fun y => p.eval y := by
      funext y
      rw [Polynomial.deriv, hq]
    have hηε : η ≤ ε := by
      apply (div_le_iff₀ hden).mpr
      nlinarith only [hM, hε.le]
    have hηM : η * M ≤ ε := by
      change ε / (1 + M) * M ≤ ε
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hden).mpr
      nlinarith only [hε.le]
    refine ⟨q, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => simpa only [iteratedDeriv_zero] using hq₀
      | succ k =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ', hq']
        exact hp₀ k (by omega)
    · intro k hk x hx
      cases k with
      | zero =>
        simp only [iteratedDeriv_zero]
        have h := (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
          (f := fun y => q.eval y - f y) (C := η)
          (fun y _ => q.differentiableAt.sub (hf.differentiable (by norm_num) y))
          (fun y hy => by
            change ‖deriv ((fun y => q.eval y) - f) y‖ ≤ η
            rw [deriv_sub q.differentiableAt (hf.differentiable (by norm_num) y),
              Polynomial.deriv, Real.norm_eq_abs, hq]
            simpa only [iteratedDeriv_zero] using hp 0 (Nat.zero_le n) y hy)
          (show (0 : ℝ) ∈ Icc (-M) M from ⟨neg_nonpos.mpr hM, hM⟩) hx
        have hv : |q.eval x - f x| ≤ η * |x| := by
          simpa only [hq₀, sub_self, sub_zero, Real.norm_eq_abs] using h
        exact hv.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr hx) hη.le).trans hηM)
      | succ k =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ', hq']
        exact (hp k (by omega) x hx).trans hηε

theorem iteratedDeriv_rescaledRealTest {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (κ x : ℝ) (k : ℕ) :
    iteratedDeriv k (rescaledRealTest f κ) x =
      iteratedDeriv k f (x / κ ^ 2) / κ ^ (2 * k) := by
  have he : rescaledRealTest f κ = fun y => f ((κ ^ 2)⁻¹ * y) := by
    funext y
    simp only [rescaledRealTest, div_eq_mul_inv, mul_comm]
  rw [he, iteratedDeriv_comp_const_mul (hf.of_le (by simp)) (κ ^ 2)⁻¹]
  simp only [inv_pow, ← pow_mul, div_eq_mul_inv, mul_comm]

theorem exists_polynomial_Cn_rescaled_approximation (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {M δ ε : ℝ} (hM : 0 ≤ M)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ q : ℝ[X],
      (∀ k ≤ n, iteratedDeriv k (fun y => q.eval y) 0 = iteratedDeriv k f 0) ∧
      ∀ κ : ℝ, δ ≤ κ → ∀ k ≤ n, ∀ x : ℝ, x / κ ^ 2 ∈ Icc (-M) M →
        |iteratedDeriv k (rescaledRealTest (fun y => q.eval y) κ) x -
          iteratedDeriv k (rescaledRealTest f κ) x| ≤ ε := by
  let D := 1 + ∑ k ∈ Finset.range (n + 1), (δ ^ (2 * k))⁻¹
  have hs : 0 ≤ ∑ k ∈ Finset.range (n + 1), (δ ^ (2 * k))⁻¹ :=
    Finset.sum_nonneg fun k _ => inv_nonneg.mpr (pow_nonneg hδ.le _)
  have hD : 0 < D := by dsimp only [D]; linarith only [hs]
  let η := ε / D
  have hη : 0 < η := div_pos hε hD
  obtain ⟨q, hq₀, hq⟩ := exists_polynomial_Cn_approximation n hf hM hη
  have hqdiff : ContDiff ℝ ∞ (fun y => q.eval y) := q.contDiff_aeval ∞
  refine ⟨q, hq₀, ?_⟩
  intro κ hκ k hk x hx
  rw [iteratedDeriv_rescaledRealTest hqdiff,
    iteratedDeriv_rescaledRealTest hf, ← sub_div, abs_div,
    abs_of_pos (pow_pos (hδ.trans_le hκ) _)]
  have hsingle : (δ ^ (2 * k))⁻¹ ≤ D := by
    have h := Finset.single_le_sum
      (fun j (_ : j ∈ Finset.range (n + 1)) =>
        inv_nonneg.mpr (pow_nonneg hδ.le (2 * j)))
      (show k ∈ Finset.range (n + 1) from Finset.mem_range.mpr (by omega))
    dsimp only [D]
    linarith only [h]
  calc
    _ ≤ η / κ ^ (2 * k) :=
      div_le_div_of_nonneg_right (hq k hk _ hx) (pow_nonneg (hδ.trans_le hκ).le _)
    _ ≤ η / δ ^ (2 * k) :=
      div_le_div_of_nonneg_left hη.le (pow_pos hδ _)
        (pow_le_pow_left₀ hδ.le hκ _)
    _ ≤ η * D := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsingle hη.le
    _ = ε := div_mul_cancel₀ _ hD.ne'

end HighDimensionalNeumannPolya
