module

public import HighDimensionalNeumannPolya.FiniteHilbertBlockCount
public import HighDimensionalNeumannPolya.AppendedCompression

/-! Inverse and link identities for the full block family. A single
polar factorization of the whole interaction suffices. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {ι : Type} [Fintype ι] {H : ι → Type}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def rowColumn (C : K →L[ℂ] PiLp 2 H) (i : ι) := (PiLp.proj 2 H i).comp C
def rowEntry (E : PiLp 2 H →L[ℂ] PiLp 2 H) (i j : ι) :=
  (PiLp.proj 2 H i).comp (E.comp (PiLp.proj 2 H j).adjoint)

omit [∀ i, CompleteSpace (H i)] in
theorem finiteHilbertDiagonal_units (A : ∀ i, H i →L[ℂ] H i) (ha : ∀ i, IsUnit (A i)) :
    IsUnit (finiteHilbertDiagonal A) ∧
    Ring.inverse (finiteHilbertDiagonal A) = finiteHilbertDiagonal (fun i => Ring.inverse (A i)) := by
  let B := finiteHilbertDiagonal (fun i => Ring.inverse (A i))
  have h : finiteHilbertDiagonal A * B = 1 := by
    ext x i
    exact congrArg (fun R : H i →L[ℂ] H i => R (x i)) (Ring.mul_inverse_cancel _ (ha i))
  have h' : B * finiteHilbertDiagonal A = 1 := by
    ext x i
    exact congrArg (fun R : H i →L[ℂ] H i => R (x i)) (Ring.inverse_mul_cancel _ (ha i))
  let u : (PiLp 2 H →L[ℂ] PiLp 2 H)ˣ := ⟨_,_,h,h'⟩
  exact ⟨⟨u,rfl⟩,Ring.inverse_unit u⟩

theorem compressedResolvent_diagonal (A : ∀ i, H i →L[ℂ] H i) (ha : ∀ i, IsUnit (A i))
    (C : K →L[ℂ] PiLp 2 H) :
    compressedResolvent (finiteHilbertDiagonal A) C =
      ∑ i, compressedResolvent (A i) (rowColumn C i) := by
  rw [compressedResolvent, (finiteHilbertDiagonal_units A ha).2]
  ext x
  apply ext_inner_left ℂ
  intro y
  simp only [sum_apply, compressedResolvent, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, finiteHilbertDiagonal_apply,
    inner_sum, rowColumn, PiLp.proj_apply]

theorem compressedResolvent_row_link (A : ∀ i, H i →L[ℂ] H i)
    (C : K →L[ℂ] PiLp 2 H) (J : K →L[ℂ] K) (i j : ι) :
    compressedResolvent (A i) (rowColumn C i) * J *
        compressedResolvent (A j) (rowColumn C j) =
      inverseLink (A i) (A j) (rowColumn C i) (rowEntry (C.comp (J.comp C.adjoint)) i j)
        (rowColumn C j) := by
  simp only [compressedResolvent, inverseLink, rowColumn, rowEntry, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

theorem compressedResolvent_diagonal_link (A : ∀ i, H i →L[ℂ] H i) (ha : ∀ i, IsUnit (A i))
    (C : K →L[ℂ] PiLp 2 H) (J : K →L[ℂ] K) :
    let L := compressedResolvent (finiteHilbertDiagonal A) C
    L * J * L =
      ∑ i, ∑ j, inverseLink (A i) (A j) (rowColumn C i)
        (rowEntry (C.comp (J.comp C.adjoint)) i j) (rowColumn C j) := by
  dsimp only
  rw [compressedResolvent_diagonal A ha,Finset.sum_mul,Finset.sum_mul]
  simp_rw [Finset.mul_sum,compressedResolvent_row_link]

end HighDimensionalNeumannPolya
