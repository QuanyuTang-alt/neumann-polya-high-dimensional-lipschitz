module

public import HighDimensionalNeumannPolya.DiagonalChannel

/-! The exact two-sided expansion of a coupled link into free links.
The two families of channels may act on different row spaces. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
namespace DiagonalChannel

variable {P H G W K H' G' W' J : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [CompleteSpace G']
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W']
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem reconstruction (D : ι → DiagonalChannel P H G W) {A : P → H →L[ℂ] H}
    (C : K →L[ℂ] H) {Q : G →L[ℂ] H} (hq : ∑ i, (D i).B.comp (D i).F = Q)
    {p : P} (ha : IsUnit (A p)) (hm : ∀ i, IsUnit ((D i).M p))
    (he : ∀ i, (D i).exactAt A p) :
    inverseBlock (A p) C Q =
      ∑ i, ((D i).reference A C p).comp (D i).F := by
  simp_rw [fun i => (D i).reference_eq A C ha (hm i) (he i)]
  rw [← hq]
  ext x
  simp only [inverseBlock, ContinuousLinearMap.comp_apply, sum_apply,map_sum]

def middle (D : DiagonalChannel P H G W) (E : DiagonalChannel P H' G' W')
    (Y : G' →L[ℂ] G) := D.F.comp (Y.comp E.F.adjoint)

def expandedLink (D : DiagonalChannel P H G W) (E : DiagonalChannel P H' G' W')
    (A : P → H →L[ℂ] H) (A' : P → H' →L[ℂ] H') (C : K →L[ℂ] H)
    (Y : G' →L[ℂ] G) (R : J →L[ℂ] H') (p : P) :=
  (D.outside A C p).comp ((inverseLink (D.M p) (E.M p) (D.columns C)
    (D.middle E Y) (E.columns R)).comp (E.outside A' R p).adjoint)

theorem expandedLink_eq (D : DiagonalChannel P H G W) (E : DiagonalChannel P H' G' W')
    (A : P → H →L[ℂ] H) (A' : P → H' →L[ℂ] H') (C : K →L[ℂ] H)
    (Y : G' →L[ℂ] G) (R : J →L[ℂ] H') (p : P) (hm : IsSelfAdjoint (E.M p)) :
    D.expandedLink E A A' C Y R p =
      ((D.reference A C p).comp D.F).comp (Y.comp ((E.reference A' R p).comp E.F).adjoint) := by
  have hi : (Ring.inverse (E.M p)).adjoint = Ring.inverse (E.M p) := hm.ringInverse
  simp only [expandedLink,middle,inverseLink,reference,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,hi,ContinuousLinearMap.comp_assoc]

set_option maxHeartbeats 1000000 in
theorem expansion (D : ι → DiagonalChannel P H G W) (E : ι' → DiagonalChannel P H' G' W')
    {A : P → H →L[ℂ] H} {A' : P → H' →L[ℂ] H'} (C : K →L[ℂ] H)
    (Y : G' →L[ℂ] G) (R : J →L[ℂ] H') {Q : G →L[ℂ] H} {Q' : G' →L[ℂ] H'}
    (hq : ∑ i, (D i).B.comp (D i).F = Q) (hq' : ∑ i, (E i).B.comp (E i).F = Q')
    {p : P} (ha : IsUnit (A p)) (ha' : IsUnit (A' p)) (hs' : IsSelfAdjoint (A' p))
    (hm : ∀ i, IsUnit ((D i).M p)) (hm' : ∀ j, IsUnit ((E j).M p))
    (hs : ∀ j, IsSelfAdjoint ((E j).M p))
    (he : ∀ i, (D i).exactAt A p) (he' : ∀ j, (E j).exactAt A' p) :
    inverseLink (A p) (A' p) C (Q.comp (Y.comp Q'.adjoint)) R =
      ∑ i, ∑ j, (D i).expandedLink (E j) A A' C Y R p := by
  have hi : (Ring.inverse (A' p)).adjoint = Ring.inverse (A' p) := hs'.ringInverse
  have h : inverseLink (A p) (A' p) C (Q.comp (Y.comp Q'.adjoint)) R =
      (inverseBlock (A p) C Q).comp (Y.comp (inverseBlock (A' p) R Q').adjoint) := by
    simp only [inverseLink,inverseBlock,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint,hi,ContinuousLinearMap.comp_assoc]
  rw [h,reconstruction D C hq ha hm he,reconstruction E R hq' ha' hm' he',map_sum]
  simp_rw [fun i j => (D i).expandedLink_eq (E j) A A' C Y R p (hs j)]
  ext x
  simp only [ContinuousLinearMap.comp_apply,sum_apply,map_sum]
  exact Finset.sum_comm

end DiagonalChannel
end HighDimensionalNeumannPolya
