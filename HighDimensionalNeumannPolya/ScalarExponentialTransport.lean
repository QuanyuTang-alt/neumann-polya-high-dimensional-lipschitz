module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Quantitative integration of R' = R + error on a bounded real interval. -/

@[expose] public noncomputable section

open Set

namespace HighDimensionalNeumannPolya

theorem scalarExponentialTransport {R R' : ℝ → ℂ} {V C : ℝ}
    (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hR : ∀ s ∈ Icc (-V) V, HasDerivAt R (R' s) s)
    (herr : ∀ s ∈ Icc (-V) V, ‖R' s - R s‖ ≤ C)
    {v : ℝ} (hv : |v| ≤ V) :
    ‖R v - (Real.exp v : ℂ) * R 0‖ ≤ Real.exp V ^ 2 * V * C := by
  let F : ℝ → ℂ := fun s => (Real.exp (-s) : ℂ) * R s
  let D : ℝ → ℂ := fun s => (Real.exp (-s) : ℂ) * (R' s - R s)
  have hd (s : ℝ) (hs : s ∈ Icc (-V) V) : HasDerivAt F (D s) s := by
    have hexp := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hexp
    have hc' : HasDerivAt (fun x : ℝ => (Real.exp (-x) : ℂ))
        (-(Real.exp (-s) : ℂ)) s := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply,
        mul_neg_one, Complex.ofReal_neg] using! hc
    have h := hc'.mul (hR s hs)
    change HasDerivAt F
      (-(Real.exp (-s) : ℂ) * R s + (Real.exp (-s) : ℂ) * R' s) s at h
    convert h using 1
    dsimp only [D]
    ring
  have hb (s : ℝ) (hs : s ∈ Icc (-V) V) : ‖D s‖ ≤ Real.exp V * C := by
    have he : Real.exp (-s) ≤ Real.exp V := Real.exp_le_exp.mpr (by linarith only [hs.1])
    change ‖(Real.exp (-s) : ℂ) * (R' s - R s)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul he (herr s hs) (norm_nonneg _) (Real.exp_pos _).le
  have hvcc : v ∈ Icc (-V) V := abs_le.mp hv
  have hzero : (0 : ℝ) ∈ Icc (-V) V := ⟨by linarith, hV⟩
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := D) (C := Real.exp V * C)
    (fun s hs => (hd s hs).hasDerivWithinAt) hb (convex_Icc (-V) V) hzero hvcc
  have hm' : ‖F v - F 0‖ ≤ Real.exp V * C * V := by
    have hcv : 0 ≤ Real.exp V * C := mul_nonneg (Real.exp_pos _).le hC
    exact hm.trans (by simpa only [sub_zero, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left hv hcv)
  have he : (Real.exp v : ℂ) * (Real.exp (-v) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one]
  have hidentity : R v - (Real.exp v : ℂ) * R 0 =
      (Real.exp v : ℂ) * (F v - F 0) := by
    dsimp only [F]
    rw [neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, mul_sub, ← mul_assoc, he,
      one_mul]
  rw [hidentity, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hev : Real.exp v ≤ Real.exp V := Real.exp_le_exp.mpr hvcc.2
  calc
    Real.exp v * ‖F v - F 0‖ ≤ Real.exp V * (Real.exp V * C * V) :=
      mul_le_mul hev hm' (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp V ^ 2 * V * C := by ring

end HighDimensionalNeumannPolya
