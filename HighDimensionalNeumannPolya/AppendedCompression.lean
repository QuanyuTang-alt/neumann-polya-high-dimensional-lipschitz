module

public import HighDimensionalNeumannPolya.FiniteReferenceColumns
public import HighDimensionalNeumannPolya.ProductTruncation

/-! Recovering rectangular subblocks from a common self-adjoint
compression. The two slots have norm at most one. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

variable {H K J G : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace K] [CompleteSpace J] in
theorem fstL_contraction : ‖WithLp.fstL 2 ℂ K J‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact WithLp.norm_fst_le K v

omit [CompleteSpace K] [CompleteSpace J] in
theorem sndL_contraction : ‖WithLp.sndL 2 ℂ K J‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact WithLp.norm_snd_le K v

theorem adjoint_contraction {C : K →L[ℂ] J} (hc : ‖C‖ ≤ 1) : ‖C.adjoint‖ ≤ 1 := by
  rwa [ContinuousLinearMap.adjoint.norm_map]

theorem append_fst (C : K →L[ℂ] H) (R : J →L[ℂ] H) :
    (finiteAppendColumns C R).comp (WithLp.fstL 2 ℂ K J).adjoint = C := by
  apply ContinuousLinearMap.adjoint.injective
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  exact ContinuousLinearMap.ext (finiteAppendColumns_adjoint_fst C R)

theorem append_snd (C : K →L[ℂ] H) (R : J →L[ℂ] H) :
    (finiteAppendColumns C R).comp (WithLp.sndL 2 ℂ K J).adjoint = R := by
  apply ContinuousLinearMap.adjoint.injective
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  exact ContinuousLinearMap.ext (finiteAppendColumns_adjoint_snd C R)

def inverseBlock (A : H →L[ℂ] H) (C : K →L[ℂ] H) (R : J →L[ℂ] H) : J →L[ℂ] K :=
  C.adjoint.comp ((Ring.inverse A).comp R)

def inverseLink (A : H →L[ℂ] H) (B : G →L[ℂ] G)
    (C : K →L[ℂ] H) (E : G →L[ℂ] H) (R : J →L[ℂ] G) : J →L[ℂ] K :=
  C.adjoint.comp ((Ring.inverse A).comp (E.comp ((Ring.inverse B).comp R)))

theorem inverseBlock_eq (A : H →L[ℂ] H) (C : K →L[ℂ] H) (R : J →L[ℂ] H) :
    inverseBlock A C R = (WithLp.fstL 2 ℂ K J).comp
      ((compressedResolvent A (finiteAppendColumns C R)).comp
        (WithLp.sndL 2 ℂ K J).adjoint) := by
  have he : (WithLp.fstL 2 ℂ K J).comp (finiteAppendColumns C R).adjoint = C.adjoint :=
    ContinuousLinearMap.ext (finiteAppendColumns_adjoint_fst C R)
  rw [compressedResolvent, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
    he, ContinuousLinearMap.comp_assoc, append_snd]
  rfl

variable [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]

theorem append_hs (C : K →L[ℂ] H) (R : J →L[ℂ] H) :
    hilbertSchmidtNorm (finiteAppendColumns C R) ^ 2 =
      hilbertSchmidtNorm C ^ 2 + hilbertSchmidtNorm R ^ 2 := by
  rw [hilbertSchmidtNorm_sq, finiteAppendColumns_hilbertSchmidtSq,
    hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq,
    ENNReal.toReal_add (isHilbertSchmidt_of_finiteDimensional_domain C).ne
      (isHilbertSchmidt_of_finiteDimensional_domain R).ne]

end HighDimensionalNeumannPolya
