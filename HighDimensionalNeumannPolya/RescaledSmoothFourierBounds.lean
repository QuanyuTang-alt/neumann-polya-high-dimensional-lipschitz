module

public import HighDimensionalNeumannPolya.CutoffPolynomialFourierApproximation
public import HighDimensionalNeumannPolya.RealSmoothTests

/-!
Uniform derivative and actual Fourier bounds for the original rescaled test.
The lower scaling bound is fixed before every member of the family.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff NNReal

namespace HighDimensionalNeumannPolya

def originalRescaledComplexTest (f : ℝ → ℝ) (κ : ℝ) : ℝ → ℂ :=
  complexifiedRealTest (rescaledRealTest f κ)

theorem contDiff_originalRescaledComplexTest {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (κ : ℝ) :
    ContDiff ℝ ∞ (originalRescaledComplexTest f κ) :=
  contDiff_complexifiedRealTest (hf.comp (contDiff_id.div_const _))

theorem iteratedDeriv_originalRescaledComplexTest {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (κ x : ℝ) (k : ℕ) :
    iteratedDeriv k (originalRescaledComplexTest f κ) x =
      (iteratedDeriv k f (x / κ ^ 2) / κ ^ (2 * k) : ℝ) := by
  change iteratedDeriv k (fun y => (rescaledRealTest f κ y : ℂ)) x = _
  have hs : ContDiff ℝ ∞ (rescaledRealTest f κ) := hf.comp (contDiff_id.div_const _)
  rw [iteratedDeriv_real_to_complex hs]
  change ((iteratedDeriv k (rescaledRealTest f κ) x : ℝ) : ℂ) = _
  rw [iteratedDeriv_rescaledRealTest hf]

theorem norm_integral_originalRescaledComplexTest_derivative {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    (∫ x : ℝ, ‖iteratedDeriv k (originalRescaledComplexTest f κ) x‖) =
      κ ^ 2 / κ ^ (2 * k) * ∫ x : ℝ, ‖iteratedDeriv k f x‖ := by
  simp_rw [iteratedDeriv_originalRescaledComplexTest hf, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hκ _)]
  rw [integral_div, Measure.integral_comp_div (fun y : ℝ => |iteratedDeriv k f y|) (κ ^ 2)]
  simp only [abs_of_pos (sq_pos_of_pos hκ), smul_eq_mul]
  ring

theorem norm_integral_originalRescaledComplexTest_derivative_le {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {δ κ : ℝ} (hδ : 0 < δ) (hκ : δ ≤ κ)
    {k : ℕ} (hk : 1 ≤ k) :
    (∫ x : ℝ, ‖iteratedDeriv k (originalRescaledComplexTest f κ) x‖) ≤
      (∫ x : ℝ, ‖iteratedDeriv k f x‖) / δ ^ (2 * (k - 1)) := by
  rw [norm_integral_originalRescaledComplexTest_derivative hf (hδ.trans_le hκ)]
  have he : κ ^ (2 * k) = κ ^ 2 * κ ^ (2 * (k - 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he, div_mul_eq_div_div, div_self (pow_ne_zero _ (hδ.trans_le hκ).ne'), one_div]
  rw [mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _)
    (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hκ _)

theorem hasCompactSupport_deriv_originalRescaledComplexTest {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f)) {κ : ℝ} (hκ : 0 < κ) :
    HasCompactSupport (deriv (originalRescaledComplexTest f κ)) := by
  have he : deriv (originalRescaledComplexTest f κ) =
      fun x => ((deriv f (x / κ ^ 2) / κ ^ 2 : ℝ) : ℂ) := by
    funext x
    simpa only [iteratedDeriv_one, mul_one] using
      iteratedDeriv_originalRescaledComplexTest hf κ x 1
  rw [he]
  have hscale : HasCompactSupport (fun x : ℝ => deriv f (x / κ ^ 2)) := by
    have h := hc.comp_homeomorph (Homeomorph.mulRight₀ ((κ ^ 2)⁻¹)
      (inv_ne_zero (pow_ne_zero _ hκ.ne')))
    simpa only [Homeomorph.coe_mulRight₀, Function.comp_def, div_eq_mul_inv] using h
  exact (hscale.comp_left (g := fun y : ℝ => ((y / κ ^ 2 : ℝ) : ℂ))
    (by simp only [zero_div, Complex.ofReal_zero]))

def rescaledFourierBudget (f : ℝ → ℝ) (δ : ℝ) (j : ℕ) : ℝ :=
  Real.pi * ((∫ x : ℝ, ‖iteratedDeriv (j + 2) f x‖) / δ ^ (2 * (j + 1)) +
    (4 * Real.pi ^ 2)⁻¹ *
      ((∫ x : ℝ, ‖iteratedDeriv (j + 4) f x‖) / δ ^ (2 * (j + 3))))

theorem rescaledFourierBudget_nonneg (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    0 ≤ rescaledFourierBudget f δ j := by
  dsimp only [rescaledFourierBudget]
  positivity

theorem smoothTraceFourierConstant_originalRescaled_derivative_le {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f))
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : δ ≤ κ) (j : ℕ) :
    smoothTraceFourierConstant (iteratedDeriv j (originalRescaledComplexTest f κ)) ≤
      rescaledFourierBudget f δ j := by
  have hF := contDiff_originalRescaledComplexTest hf κ
  have hcomp := hasCompactSupport_deriv_originalRescaledComplexTest hf hc (hδ.trans_le hκ)
  have he : deriv (iteratedDeriv j (originalRescaledComplexTest f κ)) =
      iteratedDeriv j (deriv (originalRescaledComplexTest f κ)) := by
    rw [← iteratedDeriv_succ, iteratedDeriv_succ']
  have h := smoothTraceFourierConstant_le_derivative_integrals
    (smooth_iteratedDeriv hF j) (he ▸ compactSupport_iteratedDeriv hcomp j)
  have hiter (n : ℕ) :
      iteratedDeriv n (iteratedDeriv j (originalRescaledComplexTest f κ)) =
        iteratedDeriv (n + j) (originalRescaledComplexTest f κ) := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      Function.iterate_add_apply]
  rw [hiter, hiter] at h
  have h₂ := norm_integral_originalRescaledComplexTest_derivative_le hf hδ hκ
    (show 1 ≤ 2 + j by omega)
  have h₄ := norm_integral_originalRescaledComplexTest_derivative_le hf hδ hκ
    (show 1 ≤ 4 + j by omega)
  have hn₂ : 2 + j = j + 2 := by omega
  have hn₄ : 4 + j = j + 4 := by omega
  rw [hn₂, show j + 2 - 1 = j + 1 by omega] at h₂
  rw [hn₄, show j + 4 - 1 = j + 3 by omega] at h₄
  rw [hn₂, hn₄] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add h₂ (mul_le_mul_of_nonneg_left h₄ (by positivity))) Real.pi_pos.le)

theorem uniform_originalRescaled_derivative_bounds {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p q : ℝ≥0, ∀ κ : ℝ, δ ≤ κ → ∀ x : ℝ,
      ‖deriv (originalRescaledComplexTest f κ) x‖ ≤ p ∧
      ‖deriv (deriv (originalRescaledComplexTest f κ)) x‖ ≤ q := by
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  obtain ⟨P, hP⟩ := hc.exists_bound_of_continuous hdf.continuous
  obtain ⟨Q, hQ⟩ := hc.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.mp hdf).2.continuous
  have hP0 : 0 ≤ P := (norm_nonneg (deriv f 0)).trans (hP 0)
  have hQ0 : 0 ≤ Q := (norm_nonneg (deriv (deriv f) 0)).trans (hQ 0)
  refine ⟨⟨P / δ ^ 2, by positivity⟩, ⟨Q / δ ^ 4, by positivity⟩, ?_⟩
  intro κ hκ x
  have hκ0 := hδ.trans_le hκ
  constructor
  · have he := iteratedDeriv_originalRescaledComplexTest hf κ x 1
    simp only [iteratedDeriv_one, mul_one] at he
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hκ0)]
    exact (div_le_div_of_nonneg_right (hP _) (sq_nonneg κ)).trans
      (div_le_div_of_nonneg_left hP0 (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hκ 2))
  · have he := iteratedDeriv_originalRescaledComplexTest hf κ x 2
    simp only [iteratedDeriv_succ', iteratedDeriv_zero] at he
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hκ0 4)]
    exact (div_le_div_of_nonneg_right (hQ _) (pow_nonneg hκ0.le 4)).trans
      (div_le_div_of_nonneg_left hQ0 (pow_pos hδ 4) (pow_le_pow_left₀ hδ.le hκ 4))

end HighDimensionalNeumannPolya
