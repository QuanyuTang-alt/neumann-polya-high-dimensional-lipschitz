module

public import HighDimensionalNeumannPolya.HilbertSchmidtBasis

/-!
Finite Hilbert--Schmidt operators and their basis-independent complex
pairing. Absolute convergence is proved before applying polarization.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def IsHilbertSchmidt (A : H →L[ℂ] K) : Prop := hilbertSchmidtSq A < ∞

theorem isHilbertSchmidt_zero : IsHilbertSchmidt (0 : H →L[ℂ] K) := by
  simp [IsHilbertSchmidt, hilbertSchmidtSq_zero]

theorem hilbertSchmidtSq_neg (A : H →L[ℂ] K) :
    hilbertSchmidtSq (-A) = hilbertSchmidtSq A := by
  simp [hilbertSchmidtSq]

theorem IsHilbertSchmidt.neg {A : H →L[ℂ] K} (hA : IsHilbertSchmidt A) :
    IsHilbertSchmidt (-A) := by
  simpa only [IsHilbertSchmidt, hilbertSchmidtSq_neg] using hA

theorem IsHilbertSchmidt.add {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    IsHilbertSchmidt (A + B) :=
  (hilbertSchmidtSq_add_le A B).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hA, hB⟩))

theorem IsHilbertSchmidt.sub {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    IsHilbertSchmidt (A - B) := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg

section Complete

variable [CompleteSpace H] [CompleteSpace K]

theorem IsHilbertSchmidt.adjoint {A : H →L[ℂ] K} (hA : IsHilbertSchmidt A) :
    IsHilbertSchmidt A.adjoint := by
  simpa only [IsHilbertSchmidt, hilbertSchmidtSq_adjoint] using hA

omit [CompleteSpace H] [CompleteSpace K] in
theorem IsHilbertSchmidt.comp_left {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {A : H →L[ℂ] K} (hA : IsHilbertSchmidt A) (B : K →L[ℂ] L) :
    IsHilbertSchmidt (B.comp A) :=
  (hilbertSchmidtSq_comp_le B A).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA)

theorem IsHilbertSchmidt.comp_right {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L]
    {A : H →L[ℂ] K} (hA : IsHilbertSchmidt A) (B : L →L[ℂ] H) :
    IsHilbertSchmidt (A.comp B) :=
  (hilbertSchmidtSq_comp_right_le A B).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA)

theorem IsHilbertSchmidt.summable_norm_sq {ι : Type*} {A : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (b : HilbertBasis ι ℂ H) :
    Summable (fun i => ‖A (b i)‖ ^ 2) := by
  have h : (∑' i, ENNReal.ofReal (‖A (b i)‖ ^ 2)) ≠ ∞ := by
    rw [← hilbertSchmidtSq_eq_hilbertBasis_tsum A b]
    exact hA.ne
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h

theorem IsHilbertSchmidt.hasSum_norm_sq {ι : Type*} {A : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (b : HilbertBasis ι ℂ H) :
    HasSum (fun i => ‖A (b i)‖ ^ 2) (hilbertSchmidtSq A).toReal := by
  have hs := hA.summable_norm_sq b
  have he : ENNReal.ofReal (∑' i, ‖A (b i)‖ ^ 2) = hilbertSchmidtSq A := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs,
      ← hilbertSchmidtSq_eq_hilbertBasis_tsum A b]
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))] at hr
  exact hr ▸ hs.hasSum

theorem hilbertSchmidtSq_smul (a : ℂ) (A : H →L[ℂ] K) :
    hilbertSchmidtSq (a • A) = ENNReal.ofReal (‖a‖ ^ 2) * hilbertSchmidtSq A := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [hilbertSchmidtSq_eq_hilbertBasis_tsum _ b,
    hilbertSchmidtSq_eq_hilbertBasis_tsum A b]
  simp only [smul_apply, norm_smul, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.tsum_mul_left]

theorem IsHilbertSchmidt.smul {A : H →L[ℂ] K} (hA : IsHilbertSchmidt A) (a : ℂ) :
    IsHilbertSchmidt (a • A) := by
  rw [IsHilbertSchmidt, hilbertSchmidtSq_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA

theorem IsHilbertSchmidt.summable_norm_inner {ι : Type*} {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (b : HilbertBasis ι ℂ H) :
    Summable (fun i => ‖⟪A (b i), B (b i)⟫_ℂ‖) := by
  have hh (i : ι) : ‖⟪A (b i), B (b i)⟫_ℂ‖ ≤
      ‖A (b i)‖ ^ 2 + ‖B (b i)‖ ^ 2 := by
    have hc := norm_inner_le_norm (𝕜 := ℂ) (A (b i)) (B (b i))
    nlinarith [sq_nonneg (‖A (b i)‖ - ‖B (b i)‖)]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh
    ((hA.summable_norm_sq b).add (hB.summable_norm_sq b))

theorem IsHilbertSchmidt.summable_inner {ι : Type*} {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (b : HilbertBasis ι ℂ H) :
    Summable (fun i => ⟪A (b i), B (b i)⟫_ℂ) :=
  (hA.summable_norm_inner hB b).of_norm

theorem hilbertSchmidt_pairing_re {ι : Type*} {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (b : HilbertBasis ι ℂ H) :
    (∑' i, ⟪A (b i), B (b i)⟫_ℂ).re =
      ((hilbertSchmidtSq (A + B)).toReal - (hilbertSchmidtSq (A - B)).toReal) / 4 := by
  have h := ((hA.add hB).hasSum_norm_sq b).sub ((hA.sub hB).hasSum_norm_sq b)
  have hp : HasSum (fun i => (⟪A (b i), B (b i)⟫_ℂ).re)
      (((hilbertSchmidtSq (A + B)).toReal - (hilbertSchmidtSq (A - B)).toReal) / 4) := by
    convert h.div_const 4 using 1
    ext i
    simpa only [add_apply, sub_apply, pow_two, RCLike.re_eq_complex_re] using
      re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four
        (𝕜 := ℂ) (A (b i)) (B (b i))
  exact (Complex.hasSum_re (hA.summable_inner hB b).hasSum).unique hp

theorem hilbertSchmidt_pairing_im {ι : Type*} {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (b : HilbertBasis ι ℂ H) :
    (∑' i, ⟪A (b i), B (b i)⟫_ℂ).im =
      ((hilbertSchmidtSq (A - Complex.I • B)).toReal -
        (hilbertSchmidtSq (A + Complex.I • B)).toReal) / 4 := by
  have h := ((hA.sub (hB.smul Complex.I)).hasSum_norm_sq b).sub
    ((hA.add (hB.smul Complex.I)).hasSum_norm_sq b)
  have hp : HasSum (fun i => (⟪A (b i), B (b i)⟫_ℂ).im)
      (((hilbertSchmidtSq (A - Complex.I • B)).toReal -
        (hilbertSchmidtSq (A + Complex.I • B)).toReal) / 4) := by
    convert h.div_const 4 using 1
    ext i
    simpa only [add_apply, sub_apply, smul_apply, pow_two,
      RCLike.im_eq_complex_im, RCLike.I_to_complex] using
      im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four
        (𝕜 := ℂ) (A (b i)) (B (b i))
  exact (Complex.hasSum_im (hA.summable_inner hB b).hasSum).unique hp

theorem hilbertSchmidt_pairing_basis_independent {ι κ : Type*} {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) :
    ∑' i, ⟪A (b i), B (b i)⟫_ℂ = ∑' j, ⟪A (c j), B (c j)⟫_ℂ := by
  apply Complex.ext
  · rw [hilbertSchmidt_pairing_re hA hB b, hilbertSchmidt_pairing_re hA hB c]
  · rw [hilbertSchmidt_pairing_im hA hB b, hilbertSchmidt_pairing_im hA hB c]

end Complete

end HighDimensionalNeumannPolya
