module

public import HighDimensionalNeumannPolya.FiniteKernelCongruence

/-!
Both rectangular Schur congruences preserve perturbed nullity. Thus
the exact Schur difference also holds for an inclusive perturbed
count, including a singular endpoint.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def finitePairBlockDiagonalKernelEquiv (A : H →L[ℂ] H) (D : K →L[ℂ] K) :
    (finitePairBlock A (0 : K →L[ℂ] H) 0 D).ker ≃ₗ[ℂ] A.ker × D.ker where
  toFun v := (⟨v.val.fst, by
    have hv : finitePairBlock A (0 : K →L[ℂ] H) 0 D v.val = 0 := v.property
    have h := congrArg (fun w : HilbertPair H K => w.fst) hv
    change A v.val.fst + 0 = 0 at h
    change A v.val.fst = 0
    simpa only [add_zero] using h⟩,
    ⟨v.val.snd, by
    have hv : finitePairBlock A (0 : K →L[ℂ] H) 0 D v.val = 0 := v.property
    have h := congrArg (fun w : HilbertPair H K => w.snd) hv
    change 0 + D v.val.snd = 0 at h
    change D v.val.snd = 0
    simpa only [zero_add] using h⟩)
  invFun v := ⟨WithLp.toLp 2 (v.1.val, v.2.val), by
    change finitePairBlock A (0 : K →L[ℂ] H) 0 D
      (WithLp.toLp 2 (v.1.val, v.2.val)) = 0
    apply hilbertPair_ext
    · change A v.1.val + 0 = 0
      simpa only [add_zero] using (show A v.1.val = 0 from v.1.property)
    · change 0 + D v.2.val = 0
      simpa only [zero_add] using (show D v.2.val = 0 from v.2.property)⟩
  left_inv v := Subtype.ext (hilbertPair_ext rfl rfl)
  right_inv v := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

omit [CompleteSpace H] [CompleteSpace K] in
theorem finitePairBlockDiagonal_nullity
    (A : H →L[ℂ] H) (D : K →L[ℂ] K) :
    Module.finrank ℂ (finitePairBlock A (0 : K →L[ℂ] H) 0 D).ker =
      Module.finrank ℂ A.ker + Module.finrank ℂ D.ker := by
  rw [(finitePairBlockDiagonalKernelEquiv A D).finrank_eq, Module.finrank_prod]

theorem finitePairBlockDiagonal_inclusiveCount
    (inclusive : Bool) (A : H →L[ℂ] H) (D : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hD : IsSelfAdjoint D) :
    finiteMatrixNegativeCountWithInclusion inclusive
        (finitePairBlock A (0 : K →L[ℂ] H) 0 D) =
      finiteMatrixNegativeCountWithInclusion inclusive A +
        finiteMatrixNegativeCountWithInclusion inclusive D := by
  have hAD : IsSelfAdjoint (finitePairBlock A (0 : K →L[ℂ] H) 0 D) := by
    simpa only [map_zero] using finitePairBlock_isSelfAdjoint A 0 D hA hD
  rw [finiteMatrixNegativeCountWithInclusion_eq inclusive _ hAD,
    finiteMatrixNegativeCountWithInclusion_eq inclusive A hA,
    finiteMatrixNegativeCountWithInclusion_eq inclusive D hD,
    finiteMatrixNegativeCount_finitePairBlockDiagonal A D hA hD,
    finitePairBlockDiagonal_nullity A D]
  cases inclusive <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem finitePairBlock_nullity_upperSchur
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hAu : IsUnit A) :
    Module.finrank ℂ (finitePairBlock A C C.adjoint J).ker =
      Module.finrank ℂ A.ker + Module.finrank ℂ (J - compressedResolvent A C).ker := by
  have he := finiteKernelDimension_invertible_congruence (finitePairBlock A C C.adjoint J)
    (finitePairUpperShear (-(Ring.inverse A).comp C)) (finitePairUpperShear_isUnit _)
  rw [finitePairBlock_upperSchur_congruence A C J hA hAu,
    finitePairBlockDiagonal_nullity] at he
  exact he.symm

theorem finitePairBlock_nullity_lowerSchur
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hJ : IsSelfAdjoint J) (hJu : IsUnit J) :
    Module.finrank ℂ (finitePairBlock A C C.adjoint J).ker =
      Module.finrank ℂ (A - compressedResolvent J C.adjoint).ker +
        Module.finrank ℂ J.ker := by
  have he := finiteKernelDimension_invertible_congruence (finitePairBlock A C C.adjoint J)
    (finitePairLowerShear (-(Ring.inverse J).comp C.adjoint)) (finitePairLowerShear_isUnit _)
  rw [finitePairBlock_lowerSchur_congruence A C J hJ hJu,
    finitePairBlockDiagonal_nullity] at he
  exact he.symm

theorem finiteSchur_perturbed_nullity
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A) (hJu : IsUnit J) :
    Module.finrank ℂ (A - compressedResolvent J C.adjoint).ker =
      Module.finrank ℂ (J - compressedResolvent A C).ker := by
  have he := (finitePairBlock_nullity_lowerSchur A C J hJ hJu).symm.trans
    (finitePairBlock_nullity_upperSchur A C J hA hAu)
  have hAk : Module.finrank ℂ A.ker = 0 := by
    rw [continuousLinearMap_ker_eq_bot_of_isUnit A hAu]
    exact finrank_bot ℂ H
  have hJk : Module.finrank ℂ J.ker = 0 := by
    rw [continuousLinearMap_ker_eq_bot_of_isUnit J hJu]
    exact finrank_bot ℂ K
  rw [hAk, hJk] at he
  simpa only [add_zero, zero_add] using he

theorem finiteMatrixNegativeCountWithInclusion_schur_difference
    (inclusive : Bool) (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A) (hJu : IsUnit J) :
    (finiteMatrixNegativeCountWithInclusion inclusive
        (A - compressedResolvent J C.adjoint) : ℝ) -
        finiteMatrixNegativeCount A =
      (finiteMatrixNegativeCountWithInclusion inclusive
        (J - compressedResolvent A C) : ℝ) - finiteMatrixNegativeCount J := by
  rw [finiteMatrixNegativeCountWithInclusion_eq inclusive _
      (hA.sub (compressedResolvent_selfAdjoint hJ C.adjoint)),
    finiteMatrixNegativeCountWithInclusion_eq inclusive _
      (hJ.sub (compressedResolvent_selfAdjoint hA C)),
    finiteSchur_perturbed_nullity A C J hA hJ hAu hJu, Nat.cast_add, Nat.cast_add]
  have he := finiteMatrixNegativeCount_schur_difference A C J hA hJ hAu hJu
  linarith

theorem finiteMatrixNegativeCountWithInclusion_involution_schur_difference
    (inclusive : Bool) (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A) (hJ2 : J * J = 1) :
    (finiteMatrixNegativeCountWithInclusion inclusive
        (A - C.comp (J.comp C.adjoint)) : ℝ) - finiteMatrixNegativeCount A =
      (finiteMatrixNegativeCountWithInclusion inclusive
        (J - compressedResolvent A C) : ℝ) - finiteMatrixNegativeCount J := by
  have hJu : IsUnit J := ⟨⟨J, J, hJ2, hJ2⟩, rfl⟩
  have hi : Ring.inverse J = J := by
    calc
      _ = Ring.inverse J * (J * J) := by rw [hJ2, mul_one]
      _ = (Ring.inverse J * J) * J := (mul_assoc _ _ _).symm
      _ = J := by rw [Ring.inverse_mul_cancel J hJu, one_mul]
  have he := finiteMatrixNegativeCountWithInclusion_schur_difference
    inclusive A C J hA hJ hAu hJu
  simpa only [compressedResolvent, ContinuousLinearMap.adjoint_adjoint, hi] using he

theorem finiteMatrixNegativeCountWithInclusion_projected_schur_difference
    (inclusive : Bool) (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A)
    (S : Submodule ℂ K) (hJ2 : J * J = S.starProjection) :
    (finiteMatrixNegativeCountWithInclusion inclusive
        (A - C.comp (J.comp C.adjoint)) : ℝ) - finiteMatrixNegativeCount A =
      (finiteMatrixNegativeCountWithInclusion inclusive (projectedInvolution J S -
        S.subtypeL.adjoint.comp ((compressedResolvent A C).comp S.subtypeL)) : ℝ) -
        finiteMatrixNegativeCount (projectedInvolution J S) := by
  have he := finiteMatrixNegativeCountWithInclusion_involution_schur_difference
    inclusive A (C.comp S.subtypeL) (projectedInvolution J S) hA
    (projectedInvolution_isSelfAdjoint J hJ S) hAu (projectedInvolution_square J hJ S hJ2)
  have hL : compressedResolvent A (C.comp S.subtypeL) =
      S.subtypeL.adjoint.comp ((compressedResolvent A C).comp S.subtypeL) := by
    simp only [compressedResolvent, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_assoc]
  rw [projectedInvolution_interaction C J hJ S hJ2, hL] at he
  exact he

end HighDimensionalNeumannPolya
