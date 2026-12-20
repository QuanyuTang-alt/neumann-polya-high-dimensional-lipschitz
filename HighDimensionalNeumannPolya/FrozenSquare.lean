module

public import HighDimensionalNeumannPolya.AdjointIndex

/-!
The square-completion algebra for frozen trial operators. All operators
are genuine bounded maps on Hilbert spaces. The numerator is independent
of the modulation vector, and the denominator contains its momentum
shift. No counting or analytic comparison estimate is assumed here.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.FrozenTrial

variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ H] [InnerProductSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K] {d : ℕ}

def gram (T : H →L[ℂ] K) : H →L[ℂ] H := T.adjoint.comp T

theorem gram_inner (T : H →L[ℂ] K) (f g : H) :
    ⟪f, gram T g⟫_ℂ = ⟪T f, T g⟫_ℂ := by
  exact ContinuousLinearMap.adjoint_inner_right T f (T g)

theorem gram_inner_left (T : H →L[ℂ] K) (f g : H) :
    ⟪gram T f, g⟫_ℂ = ⟪T f, T g⟫_ℂ := by
  exact ContinuousLinearMap.adjoint_inner_left T g (T f)

theorem gram_selfAdjoint (T : H →L[ℂ] K) : IsSelfAdjoint (gram T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪gram T f, g⟫_ℂ = ⟪f, gram T g⟫_ℂ
  rw [gram_inner, gram_inner_left]

theorem gram_re (T : H →L[ℂ] K) (f : H) :
    (⟪f, gram T f⟫_ℂ).re = ‖T f‖ ^ 2 := by
  rw [gram_inner]
  change RCLike.re (inner ℂ (T f) (T f)) = _
  exact inner_self_eq_norm_sq _

theorem square_re (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (f : H) :
    (⟪f, A (A f)⟫_ℂ).re = ‖A f‖ ^ 2 := by
  have hs : ⟪A f, A f⟫_ℂ = ⟪f, A (A f)⟫_ℂ := hA.isSymmetric f (A f)
  change (⟪f, A (A f)⟫_ℂ).re = _
  rw [← hs]
  change RCLike.re (inner ℂ (A f) (A f)) = _
  exact inner_self_eq_norm_sq _

def numerator (T : H →L[ℂ] K) (Ξ : Fin d → H →L[ℂ] H)
    (G : H →L[ℂ] H) (p t : ℝ) : H →L[ℂ] H :=
  ((2 * (p + t) : ℝ) : ℂ) • gram T + G * gram T + gram T * G -
    (2 : ℂ) • ∑ i : Fin d, gram (T.comp (Ξ i)) - gram T * gram T

def denominator (Ξ : Fin d → H →L[ℂ] H) (G : H →L[ℂ] H)
    (t : ℝ) (r : Fin d → ℝ) : H →L[ℂ] H :=
  ((t + ∑ i : Fin d, r i ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H +
    G + (2 : ℂ) • ∑ i : Fin d, (r i : ℂ) • Ξ i

theorem numerator_selfAdjoint (T : H →L[ℂ] K) (Ξ : Fin d → H →L[ℂ] H)
    (G : H →L[ℂ] H) (hG : IsSelfAdjoint G) (p t : ℝ) :
    IsSelfAdjoint (numerator T Ξ G p t) := by
  have hC := gram_selfAdjoint T
  have hlin : IsSelfAdjoint (G * gram T + gram T * G) := by
    simpa only [star_mul, hC.star_eq, hG.star_eq] using
      IsSelfAdjoint.add_star_self (G * gram T)
  have hsq : IsSelfAdjoint (gram T * gram T) := by
    simpa only [hC.star_eq] using IsSelfAdjoint.star_mul_self (gram T)
  have hreal (a : ℝ) : IsSelfAdjoint (a : ℂ) := by simp [isSelfAdjoint_iff]
  have hsum : IsSelfAdjoint (∑ i : Fin d, gram (T.comp (Ξ i))) :=
    isSelfAdjoint_sum _ fun i _ => gram_selfAdjoint (T.comp (Ξ i))
  simpa only [numerator, add_assoc, Complex.ofReal_ofNat] using
    (((hreal (2 * (p + t))).smul hC).add hlin).sub
      ((hreal 2).smul hsum) |>.sub hsq

theorem denominator_selfAdjoint (Ξ : Fin d → H →L[ℂ] H)
    (hΞ : ∀ i, IsSelfAdjoint (Ξ i)) (G : H →L[ℂ] H) (hG : IsSelfAdjoint G)
    (t : ℝ) (r : Fin d → ℝ) : IsSelfAdjoint (denominator Ξ G t r) := by
  have hreal (a : ℝ) : IsSelfAdjoint (a : ℂ) := by simp [isSelfAdjoint_iff]
  apply ((hreal _).smul (IsSelfAdjoint.one (H →L[ℂ] H))).add hG |>.add
  apply (hreal 2).smul
  exact isSelfAdjoint_sum _ fun i _ => (hreal (r i)).smul (hΞ i)

theorem numerator_re (T : H →L[ℂ] K) (Ξ : Fin d → H →L[ℂ] H)
    (G : H →L[ℂ] H) (hG : IsSelfAdjoint G) (p t : ℝ) (f : H) :
    (⟪f, numerator T Ξ G p t f⟫_ℂ).re =
      2 * (p + t) * ‖T f‖ ^ 2 + 2 * (⟪gram T f, G f⟫_ℂ).re -
        2 * ∑ i : Fin d, ‖T (Ξ i f)‖ ^ 2 - ‖gram T f‖ ^ 2 := by
  have hg : ⟪f, G (gram T f)⟫_ℂ = ⟪G f, gram T f⟫_ℂ :=
    (hG.isSymmetric f (gram T f)).symm
  have hc : ⟪f, gram T (G f)⟫_ℂ = ⟪gram T f, G f⟫_ℂ :=
    (gram_selfAdjoint T).isSymmetric f (G f) |>.symm
  simp only [numerator, sub_apply, add_apply, smul_apply, mul_apply_eq_comp,
    inner_sub_right, inner_add_right, inner_smul_right,
    sum_apply, inner_sum, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, Complex.re_ofNat, Complex.im_ofNat]
  rw [gram_re, hg, hc, ← inner_conj_symm (𝕜 := ℂ) (G f) (gram T f),
    Complex.conj_re, square_re _ (gram_selfAdjoint T)]
  simp only [gram_re, ContinuousLinearMap.comp_apply]
  ring

theorem denominator_pairing (T : H →L[ℂ] K) (Ξ : Fin d → H →L[ℂ] H)
    (G : H →L[ℂ] H) (t : ℝ) (r : Fin d → ℝ) (f : H) :
    (⟪gram T f, denominator Ξ G t r f⟫_ℂ).re =
      (t + ∑ i : Fin d, r i ^ 2) * ‖T f‖ ^ 2 +
        (⟪gram T f, G f⟫_ℂ).re +
        2 * ∑ i : Fin d, r i * (⟪T f, T (Ξ i f)⟫_ℂ).re := by
  have hnorm : (⟪T f, T f⟫_ℂ).re = ‖T f‖ ^ 2 := by
    change RCLike.re (inner ℂ (T f) (T f)) = _
    exact inner_self_eq_norm_sq _
  simp only [denominator, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    sum_apply, inner_add_right, inner_smul_right, inner_sum,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum, gram_inner_left, hnorm,
    Complex.re_ofNat, Complex.im_ofNat]

omit [CompleteSpace H] [CompleteSpace K] in
theorem shifted_gradient_sum (T : H →L[ℂ] K) (Ξ : Fin d → H →L[ℂ] H)
    (r : Fin d → ℝ) (f : H) :
    (∑ i : Fin d, ‖T (Ξ i f) + (r i : ℂ) • T f‖ ^ 2) =
      (∑ i : Fin d, ‖T (Ξ i f)‖ ^ 2) +
        2 * (∑ i : Fin d, r i * (⟪T f, T (Ξ i f)⟫_ℂ).re) +
        (∑ i : Fin d, r i ^ 2) * ‖T f‖ ^ 2 := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right,
    ← inner_conj_symm (𝕜 := ℂ) (T (Ξ i f)) (T f),
    norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  change ‖T (Ξ i f)‖ ^ 2 +
    2 * (((r i : ℂ) * (starRingEnd ℂ) (⟪T f, T (Ξ i f)⟫_ℂ)).re) +
    r i ^ 2 * ‖T f‖ ^ 2 = _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.conj_re]

theorem square_completion (T : H →L[ℂ] K) (Ξ : Fin d → H →L[ℂ] H)
    (hΞ : ∀ i, IsSelfAdjoint (Ξ i)) (G : H →L[ℂ] H) (hG : IsSelfAdjoint G)
    (p t : ℝ) (r : Fin d → ℝ) (f : H) :
    (⟪f, (numerator T Ξ G p t -
      denominator Ξ G t r * denominator Ξ G t r) f⟫_ℂ).re =
      2 * (p * ‖T f‖ ^ 2 -
        ∑ i : Fin d, ‖T (Ξ i f) + (r i : ℂ) • T f‖ ^ 2) -
        ‖gram T f - denominator Ξ G t r f‖ ^ 2 := by
  rw [sub_apply, inner_sub_right, Complex.sub_re, numerator_re T Ξ G hG,
    mul_apply_eq_comp,
    square_re _ (denominator_selfAdjoint Ξ hΞ G hG t r),
    norm_sub_sq (𝕜 := ℂ), shifted_gradient_sum]
  have hpair := denominator_pairing T Ξ G t r f
  change RCLike.re (inner ℂ (gram T f) (denominator Ξ G t r f)) = _ at hpair
  rw [hpair]
  ring

end HighDimensionalNeumannPolya.FrozenTrial
