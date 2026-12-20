module

public import HighDimensionalNeumannPolya.AppendedCompression

/-! A self-adjoint interaction with no support hypothesis factors
through one involution. Its squared column norm is the trace norm. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def symmetricColumns (E : H →L[ℂ] H) :=
  finiteAppendColumns (polarSquareFirstColumn ((2:ℂ)⁻¹ • E))
    (polarSquareSecondColumn ((2:ℂ)⁻¹ • E))

theorem append_swap (C D : H →L[ℂ] H) :
    (finiteAppendColumns C D).comp (finitePairSwap.comp (finiteAppendColumns C D).adjoint) =
      C.comp D.adjoint + D.comp C.adjoint := by
  ext x
  simp only [ContinuousLinearMap.comp_apply,finiteAppendColumns_apply,finitePairSwap,
    finitePairBlock_fst,finitePairBlock_snd,zero_apply,one_apply_eq_self,zero_add,add_zero,
    finiteAppendColumns_adjoint_fst,finiteAppendColumns_adjoint_snd,add_apply]

theorem symmetricColumns_factor {E : H →L[ℂ] H} (he : IsSelfAdjoint E) :
    (symmetricColumns E).comp (finitePairSwap.comp (symmetricColumns E).adjoint) = E := by
  let D := (2:ℂ)⁻¹ • E
  have hh : D.adjoint = D := by
    rw [show D = _ from rfl, map_smulₛₗ, he.adjoint_eq]
    have hs : starRingEnd ℂ 2 = 2 := by
      rw [← one_add_one_eq_two, map_add, map_one]
    rw [map_inv₀,hs]
  have hv := congrArg ContinuousLinearMap.adjoint (polarSquareFirstColumn_mul_second_adjoint D)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,hh] at hv
  rw [symmetricColumns,append_swap,polarSquareFirstColumn_mul_second_adjoint,hv]
  change D+D=E
  rw [show D = _ from rfl, ← add_smul,show (2:ℂ)⁻¹+2⁻¹ = 1 by norm_num,one_smul]

theorem symmetricColumns_hs [FiniteDimensional ℂ H] (E : H →L[ℂ] H) :
    hilbertSchmidtNorm (symmetricColumns E)^2 = traceNorm E := by
  rw [symmetricColumns,append_hs,polarSquareFirstColumn_hilbertSchmidtNorm_sq,
    polarSquareSecondColumn_hilbertSchmidtNorm_sq,
    traceNorm_smul (isTraceClass_of_finiteDimensional_domain _), norm_inv,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  ring

end HighDimensionalNeumannPolya
