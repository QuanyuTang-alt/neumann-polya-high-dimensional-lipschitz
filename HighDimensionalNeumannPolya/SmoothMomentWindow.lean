module

public import HighDimensionalNeumannPolya.RescaledSmoothFourierBounds

/-!
Four derivative estimates for tests constant at high energy. Only the
derivative is required to have compact support. The size parameter can
therefore measure the difference of two shifted cutoff tests.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

structure SmoothMomentWindow (f : ℝ → ℝ) (M η : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  zero : ∀ᶠ y in 𝓝 0, f y = 0
  support : tsupport (deriv f) ⊆ Icc (-M) M
  bound : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ x, ‖iteratedDeriv k f x‖ ≤ η

namespace SmoothMomentWindow

variable {f : ℝ → ℝ} {M η : ℝ} (h : SmoothMomentWindow f M η)

include h

theorem compact : HasCompactSupport (deriv f) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h.support

theorem at_zero : f 0 = 0 := h.zero.self_of_nhds

theorem deriv_zero : deriv f 0 = 0 := by
  have he : f =ᶠ[𝓝 0] fun _ => (0 : ℝ) := h.zero
  rw [he.deriv_eq, deriv_const']

theorem complex_bound (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) (x : ℝ) :
    ‖iteratedDeriv k (complexifiedRealTest f) x‖ ≤ η := by
  unfold complexifiedRealTest
  rw [iteratedDeriv_real_to_complex h.smooth]
  simpa only [Complex.norm_real] using h.bound k hk hk' x

theorem complex_lipschitz (x y : ℝ) :
    ‖deriv (complexifiedRealTest f) x - deriv (complexifiedRealTest f) y‖ ≤ η * |x - y| := by
  have hf := (contDiff_infty_iff_deriv.mp (contDiff_complexifiedRealTest h.smooth)).2
  have hd (z : ℝ) : ‖deriv (deriv (complexifiedRealTest f)) z‖ ≤ η := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      h.complex_bound 2 (by decide) (by decide) z
  have hb := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (f := deriv (complexifiedRealTest f)) (C := η)
    (fun z _ => (contDiff_infty_iff_deriv.mp hf).1 z)
    (fun z _ => hd z) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using hb

theorem fourier (hM : 0 ≤ M) :
    smoothTraceFourierConstant (complexifiedRealTest f) ≤ compactTestFourierBound M * η := by
  have hc := hasCompactSupport_deriv_complexifiedRealTest (contDiff_infty_iff_deriv.mp
    h.smooth).1 h.compact
  have hz (k : ℕ) (x : ℝ) (hx : x ∉ Icc (-M) M) :
      iteratedDeriv (k+1) (complexifiedRealTest f) x = 0 := by
    unfold complexifiedRealTest
    rw [iteratedDeriv_real_to_complex h.smooth, iteratedDeriv_succ']
    exact Complex.ofReal_eq_zero.mpr (image_eq_zero_of_notMem_tsupport
      fun he => hx (h.support (iteratedDeriv_tsupport_subset _ k he)))
  have h₂ := compact_interval_norm_integral_le hM (hz 1)
    (fun x _ => h.complex_bound 2 (by decide) (by decide) x)
  have h₄ := compact_interval_norm_integral_le hM (hz 3)
    (fun x _ => h.complex_bound 4 (by decide) (by decide) x)
  calc
    _ ≤ _ := smoothTraceFourierConstant_le_derivative_integrals
      (contDiff_complexifiedRealTest h.smooth) hc
    _ ≤ Real.pi * (2 * M * η + (4 * Real.pi ^ 2)⁻¹ * (2 * M * η)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₂
        (mul_le_mul_of_nonneg_left h₄ (by positivity))) Real.pi_pos.le
    _ = _ := by unfold compactTestFourierBound; ring

end SmoothMomentWindow

end HighDimensionalNeumannPolya
