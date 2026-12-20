module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The scalar principal logarithm is the integral of its resolvents
along the segment from zero. Exclusion of all positive real values
keeps the entire segment in the principal logarithm's slit plane.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

def NoPositiveRealValue (z : ℂ) : Prop := ∀ r : ℝ, 0 < r → z ≠ (r : ℂ)

theorem noPositiveRealValue_re_nonpos {z : ℂ} (hz : NoPositiveRealValue z)
    (him : z.im = 0) : z.re ≤ 0 := by
  by_contra h
  have hpos : 0 < z.re := lt_of_not_ge h
  apply hz z.re hpos
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im, him]

theorem noPositiveRealValue_smul {z : ℂ} (hz : NoPositiveRealValue z)
    {s : ℝ} (hs : 0 < s) : NoPositiveRealValue ((s : ℂ) * z) := by
  intro r hr he
  apply hz (r / s) (div_pos hr hs)
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  calc
    z = ((s : ℂ)⁻¹ * (s : ℂ)) * z := by rw [inv_mul_cancel₀ hsC, one_mul]
    _ = (s : ℂ)⁻¹ * (r : ℂ) := by rw [mul_assoc, he]
    _ = (r / s : ℝ) := by rw [Complex.ofReal_div, div_eq_mul_inv, mul_comm]

theorem one_sub_scalar_mem_slitPlane {z : ℂ} (hz : NoPositiveRealValue z)
    {s : ℝ} (hs : 0 ≤ s) : 1 - (s : ℂ) * z ∈ Complex.slitPlane := by
  by_cases hs0 : s = 0
  · simp only [hs0, Complex.ofReal_zero, zero_mul, sub_zero]
    exact Complex.one_mem_slitPlane
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  by_cases him : z.im = 0
  · apply Complex.mem_slitPlane_iff.mpr
    left
    have h := mul_nonpos_of_nonneg_of_nonpos hs (noPositiveRealValue_re_nonpos hz him)
    simpa only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using (show 0 < 1 - s * z.re by linarith)
  · apply Complex.mem_slitPlane_iff.mpr
    right
    simpa only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, zero_sub] using
        (neg_ne_zero.mpr (mul_ne_zero hspos.ne' him))

theorem scalarPrincipalLog_resolvent_integrable {z : ℂ} (hz : NoPositiveRealValue z) :
    IntervalIntegrable (fun s : ℝ => z * (1 - (s : ℂ) * z)⁻¹) volume 0 1 := by
  have hc : ContinuousOn (fun s : ℝ => 1 - (s : ℂ) * z) (Icc 0 1) :=
    (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hi := hc.inv₀ (fun s hs => Complex.slitPlane_ne_zero
    (one_sub_scalar_mem_slitPlane hz hs.1))
  exact (continuousOn_const.mul hi).intervalIntegrable_of_Icc (by norm_num)

theorem scalarPrincipalLog_eq_resolvent_integral {z : ℂ} (hz : NoPositiveRealValue z) :
    Complex.log (1 - z) = -∫ s : ℝ in 0..1, z * (1 - (s : ℂ) * z)⁻¹ := by
  have hd (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => Complex.log (1 - (s : ℂ) * z))
        (-(z * (1 - (s : ℂ) * z)⁻¹)) s := by
    have hseg : 1 - (s : ℂ) * z ∈ Complex.slitPlane :=
      one_sub_scalar_mem_slitPlane hz ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs).1
    have hf : HasDerivAt (fun s : ℝ => 1 - (s : ℂ) * z) (-z) s := by
      simpa only [one_mul, id_eq] using
        (((hasDerivAt_id (s : ℂ)).mul_const z).const_sub 1).comp_ofReal
    simpa only [div_eq_mul_inv, neg_mul] using hf.clog_real hseg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (scalarPrincipalLog_resolvent_integrable hz).neg
  simpa only [intervalIntegral.integral_neg, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, zero_mul, sub_zero, Complex.log_one] using h.symm

end HighDimensionalNeumannPolya
