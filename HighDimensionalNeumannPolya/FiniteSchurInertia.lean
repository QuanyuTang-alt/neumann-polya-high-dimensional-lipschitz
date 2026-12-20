module

public import HighDimensionalNeumannPolya.FiniteRectangularBlock

/-!
The two actual Schur congruences of a rectangular self-adjoint Hilbert
block give its negative inertia and the exact difference identity.
Both inverses are genuine ring inverses of invertible operators.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem finitePairBlock_upperSchur_congruence
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hAu : IsUnit A) :
    (finitePairUpperShear (-(Ring.inverse A).comp C)).adjoint *
      finitePairBlock A C C.adjoint J *
      finitePairUpperShear (-(Ring.inverse A).comp C) =
        finitePairBlock A (0 : K →L[ℂ] H) 0 (J - compressedResolvent A C) := by
  let W := (Ring.inverse A).comp C
  have hAW : A.comp W = C := by
    ext x
    change (A * Ring.inverse A) (C x) = C x
    rw [Ring.mul_inverse_cancel A hAu, one_apply_eq_self]
  have hWA : W.adjoint.comp A = C.adjoint := by
    have he := congrArg ContinuousLinearMap.adjoint hAW
    simpa only [ContinuousLinearMap.adjoint_comp, hA.adjoint_eq] using he
  have hAWv (x) : A (W x) = C x := congrArg (fun B : K →L[ℂ] H => B x) hAW
  have hWAv (x) : W.adjoint (A x) = C.adjoint x :=
    congrArg (fun B : H →L[ℂ] K => B x) hWA
  have hT : (finitePairUpperShear (-W)).adjoint =
      finitePairBlock 1 (0 : K →L[ℂ] H) (-W.adjoint) 1 := by
    rw [finitePairUpperShear, finitePairBlock_adjoint,
      (IsSelfAdjoint.one (H →L[ℂ] H)).adjoint_eq,
      (IsSelfAdjoint.one (K →L[ℂ] K)).adjoint_eq, map_zero, map_neg]
  change (finitePairUpperShear (-W)).adjoint * finitePairBlock A C C.adjoint J *
    finitePairUpperShear (-W) = _
  rw [hT]
  ext v
  apply hilbertPair_ext <;>
    simp only [mul_apply_eq_comp, finitePairUpperShear, finitePairBlock_fst,
      finitePairBlock_snd, one_apply_eq_self, zero_apply, neg_apply, map_add, map_neg,
      zero_add, add_zero, hAWv, hWAv, sub_apply] <;>
    (try simp only [compressedResolvent, ContinuousLinearMap.comp_apply, W]) <;> abel

theorem finitePairBlock_lowerSchur_congruence
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hJ : IsSelfAdjoint J) (hJu : IsUnit J) :
    (finitePairLowerShear (-(Ring.inverse J).comp C.adjoint)).adjoint *
      finitePairBlock A C C.adjoint J *
      finitePairLowerShear (-(Ring.inverse J).comp C.adjoint) =
        finitePairBlock (A - compressedResolvent J C.adjoint) (0 : K →L[ℂ] H) 0 J := by
  let W := (Ring.inverse J).comp C.adjoint
  have hJW : J.comp W = C.adjoint := by
    ext x
    change (J * Ring.inverse J) (C.adjoint x) = C.adjoint x
    rw [Ring.mul_inverse_cancel J hJu, one_apply_eq_self]
  have hWJ : W.adjoint.comp J = C := by
    have he := congrArg ContinuousLinearMap.adjoint hJW
    simpa only [ContinuousLinearMap.adjoint_comp, hJ.adjoint_eq,
      ContinuousLinearMap.adjoint_adjoint] using he
  have hJWv (x) : J (W x) = C.adjoint x :=
    congrArg (fun B : H →L[ℂ] K => B x) hJW
  have hWJv (x) : W.adjoint (J x) = C x := congrArg (fun B : K →L[ℂ] H => B x) hWJ
  have hT : (finitePairLowerShear (-W)).adjoint =
      finitePairBlock 1 (-W.adjoint) (0 : H →L[ℂ] K) 1 := by
    rw [finitePairLowerShear, finitePairBlock_adjoint,
      (IsSelfAdjoint.one (H →L[ℂ] H)).adjoint_eq,
      (IsSelfAdjoint.one (K →L[ℂ] K)).adjoint_eq, map_zero, map_neg]
  change (finitePairLowerShear (-W)).adjoint * finitePairBlock A C C.adjoint J *
    finitePairLowerShear (-W) = _
  rw [hT]
  ext v
  apply hilbertPair_ext <;>
    simp only [mul_apply_eq_comp, finitePairLowerShear, finitePairBlock_fst,
      finitePairBlock_snd, one_apply_eq_self, zero_apply, neg_apply, map_add, map_neg,
      zero_add, add_zero, hJWv, hWJv, sub_apply] <;>
    (try simp only [compressedResolvent, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_adjoint, W]) <;> abel

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

theorem finitePairBlock_negativeCount_upperSchur
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A) :
    finiteMatrixNegativeCount (finitePairBlock A C C.adjoint J) =
      finiteMatrixNegativeCount A + finiteMatrixNegativeCount (J - compressedResolvent A C) := by
  have he := finiteMatrixNegativeCount_invertible_congruence (finitePairBlock A C C.adjoint J)
    (finitePairBlock_isSelfAdjoint A C J hA hJ)
    (finitePairUpperShear (-(Ring.inverse A).comp C)) (finitePairUpperShear_isUnit _)
  rw [finitePairBlock_upperSchur_congruence A C J hA hAu,
    finiteMatrixNegativeCount_finitePairBlockDiagonal A _ hA
      (hJ.sub (compressedResolvent_selfAdjoint hA C))] at he
  exact he.symm

theorem finitePairBlock_negativeCount_lowerSchur
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hJu : IsUnit J) :
    finiteMatrixNegativeCount (finitePairBlock A C C.adjoint J) =
      finiteMatrixNegativeCount (A - compressedResolvent J C.adjoint) +
        finiteMatrixNegativeCount J := by
  have he := finiteMatrixNegativeCount_invertible_congruence (finitePairBlock A C C.adjoint J)
    (finitePairBlock_isSelfAdjoint A C J hA hJ)
    (finitePairLowerShear (-(Ring.inverse J).comp C.adjoint)) (finitePairLowerShear_isUnit _)
  rw [finitePairBlock_lowerSchur_congruence A C J hJ hJu,
    finiteMatrixNegativeCount_finitePairBlockDiagonal _ J
      (hA.sub (compressedResolvent_selfAdjoint hJ C.adjoint)) hJ] at he
  exact he.symm

theorem finiteMatrixNegativeCount_schur_difference
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A) (hJu : IsUnit J) :
    (finiteMatrixNegativeCount (A - compressedResolvent J C.adjoint) : ℝ) -
        finiteMatrixNegativeCount A =
      (finiteMatrixNegativeCount (J - compressedResolvent A C) : ℝ) -
        finiteMatrixNegativeCount J := by
  have he := (finitePairBlock_negativeCount_lowerSchur A C J hA hJ hJu).symm.trans
    (finitePairBlock_negativeCount_upperSchur A C J hA hJ hAu)
  have hr : (finiteMatrixNegativeCount (A - compressedResolvent J C.adjoint) : ℝ) +
        finiteMatrixNegativeCount J =
      (finiteMatrixNegativeCount A : ℝ) + finiteMatrixNegativeCount (J - compressedResolvent A C) :=
    by exact_mod_cast he
  linarith

end HighDimensionalNeumannPolya
