module

public import HighDimensionalNeumannPolya.FinitePolarRowCosts

/-!
Appending actual reference columns leaves C J C* unchanged when J is
extended by zero. The square of the extended J is exactly the
orthogonal projection onto the interaction columns.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H K R : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

def finiteAppendColumns (C : K →L[ℂ] H) (B : R →L[ℂ] H) :
    HilbertPair K R →L[ℂ] H :=
  C.comp (WithLp.fstL 2 ℂ K R) + B.comp (WithLp.sndL 2 ℂ K R)

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace R] in
@[simp] theorem finiteAppendColumns_apply (C : K →L[ℂ] H) (B : R →L[ℂ] H)
    (v : HilbertPair K R) :
    finiteAppendColumns C B v = C v.fst + B v.snd := rfl

theorem finiteAppendColumns_adjoint_fst (C : K →L[ℂ] H) (B : R →L[ℂ] H) (v : H) :
    ((finiteAppendColumns C B).adjoint v).fst = C.adjoint v := by
  apply ext_inner_left ℂ
  intro w
  have he := ContinuousLinearMap.adjoint_inner_right (finiteAppendColumns C B)
    (WithLp.toLp 2 (w, (0 : R))) v
  change ⟪w, ((finiteAppendColumns C B).adjoint v).fst⟫_ℂ +
    ⟪(0 : R), ((finiteAppendColumns C B).adjoint v).snd⟫_ℂ = ⟪C w + B 0, v⟫_ℂ at he
  rw [ContinuousLinearMap.adjoint_inner_right]
  simpa only [inner_zero_left, map_zero, add_zero] using he

theorem finiteAppendColumns_adjoint_snd (C : K →L[ℂ] H) (B : R →L[ℂ] H) (v : H) :
    ((finiteAppendColumns C B).adjoint v).snd = B.adjoint v := by
  apply ext_inner_left ℂ
  intro w
  have he := ContinuousLinearMap.adjoint_inner_right (finiteAppendColumns C B)
    (WithLp.toLp 2 ((0 : K), w)) v
  change ⟪(0 : K), ((finiteAppendColumns C B).adjoint v).fst⟫_ℂ +
    ⟪w, ((finiteAppendColumns C B).adjoint v).snd⟫_ℂ = ⟪C 0 + B w, v⟫_ℂ at he
  rw [ContinuousLinearMap.adjoint_inner_right]
  simpa only [inner_zero_left, map_zero, zero_add] using he

def finiteExtendInteraction (J : K →L[ℂ] K) : HilbertPair K R →L[ℂ] HilbertPair K R :=
  finitePairBlock J 0 0 0

theorem finiteExtendInteraction_selfAdjoint (J : K →L[ℂ] K) (hJ : IsSelfAdjoint J) :
    IsSelfAdjoint (finiteExtendInteraction (R := R) J) := by
  change (finitePairBlock J (0 : R →L[ℂ] K) 0 0).adjoint = _
  rw [finitePairBlock_adjoint, hJ.adjoint_eq]
  simp [finiteExtendInteraction]

def finiteInteractionColumnSubspace : Submodule ℂ (HilbertPair K R) :=
  (WithLp.sndL 2 ℂ K R).ker

instance finiteInteractionColumnSubspace_completeSpace :
    CompleteSpace (finiteInteractionColumnSubspace (K := K) (R := R)) :=
  (WithLp.sndL 2 ℂ K R).isClosed_ker.completeSpace_coe

theorem finiteInteractionColumnSubspace_projection :
    (finiteInteractionColumnSubspace (K := K) (R := R)).starProjection =
      finitePairBlock 1 0 0 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change (finitePairBlock 1 (0 : R →L[ℂ] K) 0 0 v).snd = 0
    simp
  · intro w hw
    have hw' : w.snd = 0 := hw
    change ⟪v.fst - (finitePairBlock 1 (0 : R →L[ℂ] K) 0 0 v).fst, w.fst⟫_ℂ +
      ⟪v.snd - (finitePairBlock 1 (0 : R →L[ℂ] K) 0 0 v).snd, w.snd⟫_ℂ = 0
    simp [hw']

theorem finiteExtendInteraction_square_projection (J : K →L[ℂ] K) (hJ2 : J * J = 1) :
    finiteExtendInteraction (R := R) J * finiteExtendInteraction J =
      (finiteInteractionColumnSubspace (K := K) (R := R)).starProjection := by
  rw [finiteInteractionColumnSubspace_projection]
  ext v
  apply hilbertPair_ext
  · change J (J v.fst + 0) + 0 = v.fst + 0
    simpa using congrArg (fun A : K →L[ℂ] K => A v.fst) hJ2
  · simp [finiteExtendInteraction]

theorem finiteAppendColumns_factorization (C : K →L[ℂ] H) (B : R →L[ℂ] H)
    (J : K →L[ℂ] K) :
    (finiteAppendColumns C B).comp
        ((finiteExtendInteraction J).comp (finiteAppendColumns C B).adjoint) =
      C.comp (J.comp C.adjoint) := by
  ext v
  change C (J (((finiteAppendColumns C B).adjoint v).fst) + 0) + B (0 + 0) = _
  rw [finiteAppendColumns_adjoint_fst]
  simp

variable [FiniteDimensional ℂ K] [FiniteDimensional ℂ R]

theorem finiteAppendColumns_hilbertSchmidtSq (C : K →L[ℂ] H) (B : R →L[ℂ] H) :
    hilbertSchmidtSq (finiteAppendColumns C B) = hilbertSchmidtSq C + hilbertSchmidtSq B := by
  classical
  let b := stdOrthonormalBasis ℂ K
  let c := stdOrthonormalBasis ℂ R
  rw [finiteHilbertSchmidtSq_eq_basis_sum _ (b.prod c),
    finiteHilbertSchmidtSq_eq_basis_sum C b, finiteHilbertSchmidtSq_eq_basis_sum B c,
    Fintype.sum_sum_type]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    simp [OrthonormalBasis.prod_apply]

end HighDimensionalNeumannPolya
