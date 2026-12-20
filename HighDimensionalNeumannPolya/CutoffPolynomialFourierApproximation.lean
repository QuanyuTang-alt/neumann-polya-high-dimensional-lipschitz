module

public import HighDimensionalNeumannPolya.HigherPolynomialTestApproximation
public import HighDimensionalNeumannPolya.CompactTestFourierError
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
The actual cutoff polynomial error has an arbitrarily small Fourier
trace constant, uniformly for every rescaling above a positive lower
bound. Polynomial and cutoff are fixed before all rescalings.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Polynomial ContDiff

namespace HighDimensionalNeumannPolya

theorem iteratedDeriv_real_to_complex {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    iteratedDeriv k (fun x => (f x : ℂ)) =
      fun x => ((iteratedDeriv k f x : ℝ) : ℂ) := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    exact (((smooth_iteratedDeriv hf k).differentiable (by norm_num) x).hasDerivAt.ofReal_comp).deriv

theorem exists_C4_cutoff_bound {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (M : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ k ≤ 4, ∀ x ∈ Icc (-M) M, ‖iteratedDeriv k χ x‖ ≤ L := by
  have hb (i : Fin 5) : ∃ b : ℝ, ∀ x ∈ Icc (-M) M, ‖iteratedDeriv i.val χ x‖ ≤ b :=
    isCompact_Icc.exists_bound_of_continuousOn
      (hχ.continuous_iteratedDeriv i.val (by simp)).continuousOn
  choose b hb using hb
  let L := ∑ i : Fin 5, |b i|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨L, hL, ?_⟩
  intro k hk x hx
  let i : Fin 5 := ⟨k, by omega⟩
  exact (hb i x hx).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j : Fin 5 => |b j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))

def cutoffRescaledPolynomialError (χ : ℝ → ℂ) (f : ℝ → ℝ)
    (q : ℝ[X]) (κ : ℝ) : ℝ → ℂ :=
  fun x => χ x * ((rescaledRealTest (fun y => q.eval y) κ x -
    rescaledRealTest f κ x : ℝ) : ℂ)

theorem exists_cutoffPolynomial_small_fourier {f : ℝ → ℝ} {χ : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ)
    {M δ ε : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hε : 0 < ε)
    (hsupport : tsupport χ ⊆ Icc (-M) M) :
    ∃ q : ℝ[X],
      (∀ k ≤ 4, iteratedDeriv k (fun y => q.eval y) 0 = iteratedDeriv k f 0) ∧
      ∀ κ : ℝ, δ ≤ κ →
        ContDiff ℝ ∞ (cutoffRescaledPolynomialError χ f q κ) ∧
        HasCompactSupport (cutoffRescaledPolynomialError χ f q κ) ∧
        cutoffRescaledPolynomialError χ f q κ 0 = 0 ∧
        deriv (cutoffRescaledPolynomialError χ f q κ) 0 = 0 ∧
        (∀ k ≤ 4, ∀ x : ℝ, ‖iteratedDeriv k
          (cutoffRescaledPolynomialError χ f q κ) x‖ ≤ ε) ∧
        smoothTraceFourierConstant (cutoffRescaledPolynomialError χ f q κ) ≤ ε := by
  obtain ⟨L, hL, hχb⟩ := exists_C4_cutoff_bound hχ M
  let C := 16 * (compactTestFourierBound M + 1) * L
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (compactTestFourierBound_nonneg hM) zero_le_one)) hL
  let η := ε / (C + 1)
  have hden : 0 < C + 1 := by linarith only [hC]
  have hη : 0 < η := div_pos hε hden
  obtain ⟨q, hq₀, hq⟩ := exists_polynomial_Cn_rescaled_approximation 4 hf
    (div_nonneg hM (sq_nonneg δ)) hδ hη
  have hqd : ContDiff ℝ ∞ (fun y => q.eval y) := q.contDiff_aeval ∞
  have hqzero : q.eval 0 = f 0 := by
    simpa only [iteratedDeriv_zero] using hq₀ 0 (by norm_num)
  have hqdzero : deriv (fun y => q.eval y) 0 = deriv f 0 := by
    simpa only [iteratedDeriv_one] using hq₀ 1 (by norm_num)
  have hχcomp : HasCompactSupport χ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) hsupport
  refine ⟨q, hq₀, ?_⟩
  intro κ hκ
  let u := rescaledRealTest (fun y => q.eval y) κ
  let v := rescaledRealTest f κ
  have hud : ContDiff ℝ ∞ u := hqd.comp (contDiff_id.div_const _)
  have hvd : ContDiff ℝ ∞ v := hf.comp (contDiff_id.div_const _)
  let h : ℝ → ℂ := fun x => ((u x - v x : ℝ) : ℂ)
  have hhd : ContDiff ℝ ∞ h := Complex.ofRealCLM.contDiff.comp (hud.sub hvd)
  have he : cutoffRescaledPolynomialError χ f q κ = χ * h := rfl
  have hzero : h 0 = 0 := by
    simp only [h, u, v, rescaledRealTest, zero_div, hqzero, sub_self, Complex.ofReal_zero]
  have hdzero : deriv h 0 = 0 := by
    have hr : deriv (u - v) 0 = 0 := by
      rw [deriv_sub (hud.differentiable (by norm_num) 0)
        (hvd.differentiable (by norm_num) 0)]
      change deriv (rescaledRealTest (fun y => q.eval y) κ) 0 -
        deriv (rescaledRealTest f κ) 0 = 0
      rw [deriv_rescaledRealTest (hqd.differentiable (by norm_num)),
        deriv_rescaledRealTest (hf.differentiable (by norm_num)), zero_div, hqdzero, sub_self]
    exact (((hud.sub hvd).differentiable (by norm_num) 0).hasDerivAt.ofReal_comp).deriv.trans
      (by
        change ((deriv (u - v) 0 : ℝ) : ℂ) = 0
        rw [hr, Complex.ofReal_zero])
  have hhbound (k : ℕ) (hk : k ≤ 4) (x : ℝ) (hx : x ∈ Icc (-M) M) :
      ‖iteratedDeriv k h x‖ ≤ η := by
    rw [iteratedDeriv_real_to_complex (hud.sub hvd)]
    change ‖((iteratedDeriv k (u - v) x : ℝ) : ℂ)‖ ≤ η
    rw [iteratedDeriv_sub (hud.of_le (by simp)).contDiffAt
        (hvd.of_le (by simp)).contDiffAt, Complex.norm_real, Real.norm_eq_abs]
    have hκpos := hδ.trans_le hκ
    have hscale : x / κ ^ 2 ∈ Icc (-(M / δ ^ 2)) (M / δ ^ 2) := by
      apply abs_le.mp
      rw [abs_div, abs_of_pos (sq_pos_of_pos hκpos)]
      exact (div_le_div_of_nonneg_right (abs_le.mpr hx) (sq_nonneg κ)).trans
        (div_le_div_of_nonneg_left hM (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hκ 2))
    exact hq κ hκ k hk x hscale
  have hCη : C * η ≤ ε := by
    calc
      _ ≤ (C + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = ε := by
        dsimp only [η]
        exact mul_div_cancel₀ _ hden.ne'
  rw [he]
  refine ⟨hχ.mul hhd, hχcomp.mul_right, ?_, ?_, ?_, ?_⟩
  · simp only [Pi.mul_apply, hzero, mul_zero]
  · rw [deriv_mul (hχ.differentiable (by norm_num) 0)
      (hhd.differentiable (by norm_num) 0), hzero, hdzero, mul_zero, mul_zero, add_zero]
  · intro k hk x
    by_cases hx : x ∈ Icc (-M) M
    · have hpow : (2 : ℝ) ^ k ≤ 16 :=
        (pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)
      have h16 : 16 * L ≤ C := by
        dsimp only [C]
        nlinarith only [mul_nonneg (compactTestFourierBound_nonneg hM) hL]
      exact (iteratedDeriv_cutoff_product_bound hχ hhd hL hχb hhbound hk hx).trans
        ((mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hpow hL).trans h16) hη.le).trans hCη)
    · have hz : iteratedDeriv k (χ * h) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem => hx (hsupport
          (tsupport_mul_subset_left (iteratedDeriv_tsupport_subset (χ * h) k hmem)))
      rw [hz, norm_zero]
      exact hε.le
  · have hbound := cutoff_C4_error_fourier_bound hχ hhd hM hL hη.le
      hsupport hχb hhbound
    have hCC : 16 * compactTestFourierBound M * L ≤ C := by
      dsimp only [C]
      nlinarith only [hL]
    exact hbound.trans ((mul_le_mul_of_nonneg_right hCC hη.le).trans hCη)

end HighDimensionalNeumannPolya
