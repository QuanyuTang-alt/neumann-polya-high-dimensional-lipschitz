module

public import HighDimensionalNeumannPolya.ScalarPrincipalLogIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The upper-side principal logarithm counts strict scalar levels. Positive
spectral values approach from below, so the logarithm approaches the
negative real axis from above and its imaginary part tends to positive pi.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

def scalarBoundaryCount (x Λ : ℝ) : ℝ := if Λ < x then 1 else 0

theorem abs_principalLog_im_le_pi (z : ℂ) :
    |(Complex.log z).im| ≤ Real.pi := by
  rw [Complex.log_im]
  exact Complex.abs_arg_le_pi z

theorem tendsto_principalLog_im_scalar_count {ι : Type*} {l : Filter ι}
    {ν : ι → ℂ} {x Λ : ℝ} (hΛ : 0 < Λ) (hne : x ≠ Λ)
    (hν : Tendsto ν l (𝓝 (x : ℂ)))
    (hsign : Λ < x → ∀ᶠ i in l, (ν i).im ≤ 0) :
    Tendsto (fun i => (Complex.log (1 - (Λ⁻¹ : ℂ) * ν i)).im) l
      (𝓝 (Real.pi * scalarBoundaryCount x Λ)) := by
  let q : ℝ := 1 - Λ⁻¹ * x
  have hq : Tendsto (fun i => 1 - (Λ⁻¹ : ℂ) * ν i) l (𝓝 (q : ℂ)) := by
    simpa only [q, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_inv] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hν)
  by_cases hx : Λ < x
  · have hqneg : q < 0 := by
      dsimp only [q]
      have h := (mul_lt_mul_of_pos_left hx (inv_pos.mpr hΛ))
      rw [inv_mul_cancel₀ hΛ.ne'] at h
      linarith
    have hs : ∀ᶠ i in l, 0 ≤ (1 - (Λ⁻¹ : ℂ) * ν i).im := by
      filter_upwards [hsign hx] with i hi
      rw [← Complex.ofReal_inv]
      simp only [Complex.sub_im, Complex.one_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_sub]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hΛ).le hi)
    have hw : Tendsto (fun i => 1 - (Λ⁻¹ : ℂ) * ν i) l
        (𝓝[{z : ℂ | 0 ≤ z.im}] (q : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hq, hs⟩
    have hh := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (by simpa only [Complex.ofReal_re] using hqneg)
      (Complex.ofReal_im q)).comp hw
    have him := Complex.continuous_im.tendsto _ |>.comp hh
    simpa only [scalarBoundaryCount, hx, ↓reduceIte, mul_one,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add,
      add_zero, Function.comp_def]
      using him
  · have hxlt : x < Λ := lt_of_le_of_ne (le_of_not_gt hx) hne
    have hqpos : 0 < q := by
      dsimp only [q]
      have h := (mul_lt_mul_of_pos_left hxlt (inv_pos.mpr hΛ))
      rw [inv_mul_cancel₀ hΛ.ne'] at h
      linarith
    have hslit : (q : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hqpos))
    have hh := (continuousAt_clog hslit).tendsto.comp hq
    have him := Complex.continuous_im.tendsto _ |>.comp hh
    simpa only [scalarBoundaryCount, hx, ↓reduceIte, mul_zero,
      Complex.log_im, Complex.arg_ofReal_of_nonneg hqpos.le, Function.comp_def] using him

theorem scalar_quotient_im_nonpos {N : ℝ} (hN : 0 ≤ N) {q : ℂ}
    (hq : 0 ≤ q.im) : ((N : ℂ) / q).im ≤ 0 := by
  rw [Complex.div_im]
  simp only [Complex.ofReal_im, Complex.ofReal_re, zero_mul, zero_div, zero_sub]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg hN hq) (Complex.normSq_nonneg q))

theorem tendsto_principalLog_im_quotient_count {ι : Type*} {l : Filter ι}
    {q : ι → ℂ} {N D Λ : ℝ} (hΛ : 0 < Λ) (hD : 0 < D)
    (hne : N / D ≠ Λ) (hq : Tendsto q l (𝓝 (D : ℂ)))
    (hsign : ∀ᶠ i in l, 0 ≤ (q i).im) :
    Tendsto (fun i => (Complex.log (1 - (Λ⁻¹ : ℂ) * ((N : ℂ) / q i))).im) l
      (𝓝 (Real.pi * scalarBoundaryCount (N / D) Λ)) := by
  apply tendsto_principalLog_im_scalar_count hΛ hne
  · rw [Complex.ofReal_div]
    convert tendsto_const_nhds.div hq (by exact_mod_cast hD.ne') using 1
  · intro h
    have hN : 0 ≤ N := by
      have hp : 0 < N / D := hΛ.trans h
      exact ((div_pos_iff_of_pos_right hD).mp hp).le
    exact hsign.mono fun _ hi => scalar_quotient_im_nonpos hN hi

end HighDimensionalNeumannPolya
