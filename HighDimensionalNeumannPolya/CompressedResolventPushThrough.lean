module

public import HighDimensionalNeumannPolya.CompressedResolventDissipativity

/-!
The manuscript's actual rectangular push-through identity. A signed
imaginary column perturbation preserves coercivity. Consequently both
inverses are genuine units and the perturbed inverse retains the same
dimension independent norm bound.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

def signedColumnPerturbation (A : H →L[ℂ] H) (C : K →L[ℂ] H) (a σ : ℝ) : H →L[ℂ] H :=
  A + (Complex.I * (σ * a : ℝ)) • C.comp C.adjoint

theorem signedColumnPerturbation_preserves_coercivity
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) {c : ℝ≥0} {a σ : ℝ}
    (ha : 0 ≤ a) (hσ : |σ| = 1)
    (hA : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A v⟫_ℂ).im) (v : H) :
    (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, signedColumnPerturbation A C a σ v⟫_ℂ).im := by
  have he : ⟪v, C (C.adjoint v)⟫_ℂ = ⟪C.adjoint v, C.adjoint v⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left C (C.adjoint v) v).symm
  have hs : σ * σ = 1 := by nlinarith [sq_abs σ]
  have hself : (⟪C.adjoint v, C.adjoint v⟫_ℂ).re = ‖C.adjoint v‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have him : (⟪C.adjoint v, C.adjoint v⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) _
  have hf : σ * (⟪v, signedColumnPerturbation A C a σ v⟫_ℂ).im =
      σ * (⟪v, A v⟫_ℂ).im + a * ‖C.adjoint v‖ ^ 2 := by
    simp only [signedColumnPerturbation, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, inner_add_right, inner_smul_right, he,
      Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, one_mul,
      zero_add, sub_zero, hself, him, mul_add, ← mul_assoc, hs]
  rw [hf]
  exact (hA v).trans (le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _)))

theorem signedColumnPerturbation_isUnit_inverse_norm_le
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) {c : ℝ≥0} (hc : 0 < c) {a σ : ℝ}
    (ha : 0 ≤ a) (hσ : |σ| = 1)
    (hA : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A v⟫_ℂ).im) :
    IsUnit (signedColumnPerturbation A C a σ) ∧
      ‖Ring.inverse (signedColumnPerturbation A C a σ)‖ ≤ (c : ℝ)⁻¹ :=
  signedImaginaryCoercivity_isUnit_inverse_norm_le _ hc hσ
    (signedColumnPerturbation_preserves_coercivity A C ha hσ hA)

theorem signedColumnPerturbation_intertwining
    {A : H →L[ℂ] H} (hA : IsUnit A) (C : K →L[ℂ] H) (a σ : ℝ) :
    (signedColumnPerturbation A C a σ).comp ((Ring.inverse A).comp C) =
      C.comp (signedDampedDenominator (compressedResolvent A C) a σ) := by
  ext w
  have hi : A (Ring.inverse A (C w)) = C w :=
    congrArg (fun T : H →L[ℂ] H => T (C w)) (Ring.mul_inverse_cancel A hA)
  simp only [signedColumnPerturbation, signedDampedDenominator, compressedResolvent,
    ContinuousLinearMap.comp_apply, add_apply, smul_apply, one_apply_eq_self,
    hi, map_add, map_smul]

theorem signedColumnPerturbation_inverse_columns
    {A : H →L[ℂ] H} (hA : IsUnit A) (C : K →L[ℂ] H) (a σ : ℝ)
    (hP : IsUnit (signedColumnPerturbation A C a σ))
    (hD : IsUnit (signedDampedDenominator (compressedResolvent A C) a σ)) :
    (Ring.inverse (signedColumnPerturbation A C a σ)).comp C =
      ((Ring.inverse A).comp C).comp
        (Ring.inverse (signedDampedDenominator (compressedResolvent A C) a σ)) := by
  ext w
  let P := signedColumnPerturbation A C a σ
  let D := signedDampedDenominator (compressedResolvent A C) a σ
  have hp (v : H) : Ring.inverse P (P v) = v :=
    congrArg (fun T : H →L[ℂ] H => T v) (Ring.inverse_mul_cancel P hP)
  have hd : D (Ring.inverse D w) = w :=
    congrArg (fun T : K →L[ℂ] K => T w) (Ring.mul_inverse_cancel D hD)
  have he := congrArg (fun T : K →L[ℂ] H => Ring.inverse P (T (Ring.inverse D w)))
    (signedColumnPerturbation_intertwining hA C a σ)
  change Ring.inverse P (P (Ring.inverse A (C (Ring.inverse D w)))) =
    Ring.inverse P (C (D (Ring.inverse D w))) at he
  rw [hp, hd] at he
  exact he.symm

theorem compressedResolvent_pushThrough
    {A : H →L[ℂ] H} (hA : IsUnit A) (C : K →L[ℂ] H) (a σ : ℝ)
    (hP : IsUnit (signedColumnPerturbation A C a σ))
    (hD : IsUnit (signedDampedDenominator (compressedResolvent A C) a σ)) :
    signedDampedResolvent (compressedResolvent A C) a σ =
      (a : ℂ) • C.adjoint.comp ((Ring.inverse (signedColumnPerturbation A C a σ)).comp C) := by
  rw [signedColumnPerturbation_inverse_columns hA C a σ hP hD]
  rfl

theorem compressedResolvent_signed_pushThrough
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) {c : ℝ≥0} (hc : 0 < c) {a σ : ℝ}
    (ha : 0 ≤ a) (hσ : |σ| = 1)
    (hA : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A v⟫_ℂ).im) :
    signedDampedResolvent (compressedResolvent A C) a σ =
      (a : ℂ) • C.adjoint.comp ((Ring.inverse (signedColumnPerturbation A C a σ)).comp C) ∧
      ‖Ring.inverse (signedColumnPerturbation A C a σ)‖ ≤ (c : ℝ)⁻¹ ∧
      ‖signedDampedResolvent (compressedResolvent A C) a σ‖ ≤ 2 := by
  have hu := signedImaginaryCoercivity_isUnit_inverse_norm_le A hc hσ hA
  have hp := signedColumnPerturbation_isUnit_inverse_norm_le A C hc ha hσ hA
  have hL : ∀ w, 0 ≤ -σ * (⟪w, compressedResolvent A C w⟫_ℂ).im :=
    compressedResolvent_opposite_imaginary_sign hu.1 C (fun v =>
      (mul_nonneg c.coe_nonneg (sq_nonneg _)).trans (hA v))
  have hd := signedDampedDenominator_isUnit_inverse_norm_le _ ha hL
  exact ⟨compressedResolvent_pushThrough hu.1 C a σ hp.1 hd.1, hp.2,
    signedDampedResolvent_norm_le_two _ ha hσ hL⟩

end HighDimensionalNeumannPolya
