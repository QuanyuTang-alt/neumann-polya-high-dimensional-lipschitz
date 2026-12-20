module

public import HighDimensionalNeumannPolya.AppendedCompression

/-! Polar factorization of an arbitrary link, with exact added
Hilbert--Schmidt costs and no singular-value-dependent constants. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

variable {H G K J V : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def matchColumns (K J V : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [CompleteSpace K] :
    HilbertPair J V →L[ℂ] HilbertPair K V :=
  (WithLp.sndL 2 ℂ K V).adjoint.comp (WithLp.sndL 2 ℂ J V)

set_option maxHeartbeats 900000 in
omit [CompleteSpace J] in
theorem matchColumns_norm : ‖matchColumns K J V‖ ≤ 1 :=
  by
    unfold matchColumns
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (adjoint_contraction (sndL_contraction (K:=K) (J:=V)))).trans
        (sndL_contraction (K:=J) (J:=V))

theorem appended_interaction (C : K →L[ℂ] H) (R : J →L[ℂ] G)
    (X : V →L[ℂ] H) (Y : V →L[ℂ] G) :
    columnInteraction (finiteAppendColumns C X) (matchColumns K J V)
      (finiteAppendColumns R Y) = X.comp Y.adjoint := by
  have he : (WithLp.sndL 2 ℂ J V).comp (finiteAppendColumns R Y).adjoint = Y.adjoint :=
    ContinuousLinearMap.ext (finiteAppendColumns_adjoint_snd R Y)
  rw [columnInteraction, matchColumns, ← ContinuousLinearMap.comp_assoc,
    append_snd, ContinuousLinearMap.comp_assoc, he]

theorem appended_polar (C : K →L[ℂ] H) (R : J →L[ℂ] G) (E : G →L[ℂ] H) :
    columnInteraction (finiteAppendColumns C (polarSquareFirstColumn E))
      (matchColumns K J G) (finiteAppendColumns R (polarSquareSecondColumn E)) = E := by
  rw [appended_interaction, polarSquareFirstColumn_mul_second_adjoint]

theorem appended_link (A : H →L[ℂ] H) (B : G →L[ℂ] G)
    (C : K →L[ℂ] H) (R : J →L[ℂ] G) (X : V →L[ℂ] H) (Y : V →L[ℂ] G) :
    inverseLink A B C (X.comp Y.adjoint) R =
      (WithLp.fstL 2 ℂ K V).comp (((compressedResolvent A (finiteAppendColumns C X)).comp
        ((matchColumns K J V).comp (compressedResolvent B (finiteAppendColumns R Y)))).comp
          (WithLp.fstL 2 ℂ J V).adjoint) := by
  have hc : (WithLp.fstL 2 ℂ K V).comp (finiteAppendColumns C X).adjoint = C.adjoint :=
    ContinuousLinearMap.ext (finiteAppendColumns_adjoint_fst C X)
  rw [← appended_interaction C R X Y]
  simp only [inverseLink, columnInteraction, compressedResolvent, ContinuousLinearMap.comp_assoc,
    append_fst]
  rw [← hc, ContinuousLinearMap.comp_assoc]

variable [FiniteDimensional ℂ K] [FiniteDimensional ℂ J] [FiniteDimensional ℂ G]

set_option maxHeartbeats 1200000 in
theorem appended_cap_bound (A : H →L[ℂ] H) (B : G →L[ℂ] G)
    (C : K →L[ℂ] H) (R : J →L[ℂ] G) (E : G →L[ℂ] H) :
    capNorm (inverseLink A B C E R) ≤
      capNorm ((compressedResolvent A (finiteAppendColumns C (polarSquareFirstColumn E))).comp
        ((matchColumns K J G).comp
          (compressedResolvent B (finiteAppendColumns R (polarSquareSecondColumn E))))) := by
  have he := appended_link A B C R (polarSquareFirstColumn E) (polarSquareSecondColumn E)
  rw [polarSquareFirstColumn_mul_second_adjoint] at he
  rw [he]
  refine (capNorm_comp_left _ _ le_rfl (fstL_contraction (K:=K) (J:=G))).trans ?_
  rw [one_mul]
  simpa only [one_mul] using capNorm_comp_right
    ((compressedResolvent A (finiteAppendColumns C (polarSquareFirstColumn E))).comp
        ((matchColumns K J G).comp
          (compressedResolvent B (finiteAppendColumns R (polarSquareSecondColumn E)))))
    (WithLp.fstL 2 ℂ J G).adjoint le_rfl (adjoint_contraction (fstL_contraction (K:=J) (J:=G)))

end HighDimensionalNeumannPolya
