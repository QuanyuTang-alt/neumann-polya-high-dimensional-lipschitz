module

public import HighDimensionalNeumannPolya.QuantitativeSmoothFourier
public import Mathlib.Data.Nat.Choose.Sum

/-!
A fixed compact cutoff converts finite C4 approximation errors into
small actual Fourier trace constants. The bounds depend only on the
cutoff and its support, not on operators or physical instances.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace HighDimensionalNeumannPolya

theorem iteratedDeriv_tsupport_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F) (k : ℕ) :
    tsupport (iteratedDeriv k f) ⊆ tsupport f := by
  induction k with
  | zero => simp only [iteratedDeriv_zero, subset_refl]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem compact_interval_norm_integral_le {g : ℝ → ℂ} {M η : ℝ}
    (hM : 0 ≤ M) (hzero : ∀ x ∉ Icc (-M) M, g x = 0)
    (hbound : ∀ x ∈ Icc (-M) M, ‖g x‖ ≤ η) :
    (∫ x : ℝ, ‖g x‖) ≤ 2 * M * η := by
  have he : (∫ x in Icc (-M) M, ‖g x‖) = ∫ x : ℝ, ‖g x‖ :=
    setIntegral_eq_integral_of_ae_compl_eq_zero
      (Filter.Eventually.of_forall fun x hx => by rw [hzero x hx, norm_zero])
  have hn := norm_setIntegral_le_of_norm_le_const
    (f := fun x => ‖g x‖) (μ := volume) (s := Icc (-M) M)
    isCompact_Icc.measure_lt_top (fun x hx => by rw [norm_norm]; exact hbound x hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    Real.volume_real_Icc_of_le (by linarith : -M ≤ M), he] at hn
  exact hn.trans_eq (by ring)

def compactTestFourierBound (M : ℝ) : ℝ :=
  Real.pi * (2 * M + (4 * Real.pi ^ 2)⁻¹ * (2 * M))

theorem compactTestFourierBound_nonneg {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ compactTestFourierBound M := by
  dsimp only [compactTestFourierBound]
  positivity

theorem compactTestFourierConstant_le {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) {M η : ℝ} (hM : 0 ≤ M)
    (hsupport : tsupport f ⊆ Icc (-M) M)
    (hsecond : ∀ x ∈ Icc (-M) M, ‖iteratedDeriv 2 f x‖ ≤ η)
    (hfourth : ∀ x ∈ Icc (-M) M, ‖iteratedDeriv 4 f x‖ ≤ η) :
    smoothTraceFourierConstant f ≤ compactTestFourierBound M * η := by
  have hcomp : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) hsupport
  have hz (k : ℕ) (x : ℝ) (hx : x ∉ Icc (-M) M) :
      iteratedDeriv k f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hsupport
      (iteratedDeriv_tsupport_subset f k h))
  have h₂ := compact_interval_norm_integral_le hM (hz 2) hsecond
  have h₄ := compact_interval_norm_integral_le hM (hz 4) hfourth
  calc
    _ ≤ _ := smoothTraceFourierConstant_le_derivative_integrals hf hcomp.deriv
    _ ≤ Real.pi * (2 * M * η + (4 * Real.pi ^ 2)⁻¹ * (2 * M * η)) := by
      gcongr
    _ = compactTestFourierBound M * η := by
      dsimp only [compactTestFourierBound]
      ring

theorem iteratedDeriv_cutoff_product_bound {χ h : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hh : ContDiff ℝ ∞ h)
    {M L η : ℝ} (hL : 0 ≤ L)
    (hχbound : ∀ k ≤ 4, ∀ x ∈ Icc (-M) M, ‖iteratedDeriv k χ x‖ ≤ L)
    (hhbound : ∀ k ≤ 4, ∀ x ∈ Icc (-M) M, ‖iteratedDeriv k h x‖ ≤ η)
    {k : ℕ} (hk : k ≤ 4) {x : ℝ} (hx : x ∈ Icc (-M) M) :
    ‖iteratedDeriv k (χ * h) x‖ ≤ (2 : ℝ) ^ k * L * η := by
  rw [iteratedDeriv_mul (hχ.of_le (by simp)).contDiffAt
    (hh.of_le (by simp)).contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1),
        ‖(k.choose i : ℂ) * iteratedDeriv i χ x * iteratedDeriv (k - i) h x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * L * η := by
      apply Finset.sum_le_sum
      intro i hi
      have hi₄ : i ≤ 4 := by have := Finset.mem_range.mp hi; omega
      have hki₄ : k - i ≤ 4 := by omega
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hχbound i hi₄ x hx) (Nat.cast_nonneg _))
        (hhbound (k - i) hki₄ x hx) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hL)
    _ = (2 : ℝ) ^ k * L * η := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose k

theorem cutoff_C4_error_fourier_bound {χ h : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hh : ContDiff ℝ ∞ h)
    {M L η : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hsupport : tsupport χ ⊆ Icc (-M) M)
    (hχbound : ∀ k ≤ 4, ∀ x ∈ Icc (-M) M, ‖iteratedDeriv k χ x‖ ≤ L)
    (hhbound : ∀ k ≤ 4, ∀ x ∈ Icc (-M) M, ‖iteratedDeriv k h x‖ ≤ η) :
    smoothTraceFourierConstant (χ * h) ≤
      (16 * compactTestFourierBound M * L) * η := by
  have hc (k : ℕ) (hk : k ≤ 4) (x : ℝ) (hx : x ∈ Icc (-M) M) :
      ‖iteratedDeriv k (χ * h) x‖ ≤ 16 * L * η := by
    have hn : (2 : ℝ) ^ k ≤ 16 := by
      exact (pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)
    exact (iteratedDeriv_cutoff_product_bound hχ hh hL hχbound hhbound hk hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hL) hη)
  have h := compactTestFourierConstant_le (hχ.mul hh) hM
    (tsupport_mul_subset_left.trans hsupport) (hc 2 (by norm_num)) (hc 4 (by norm_num))
  exact h.trans_eq (by ring)

end HighDimensionalNeumannPolya
