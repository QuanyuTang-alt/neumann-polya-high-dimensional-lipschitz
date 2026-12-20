module

public import HighDimensionalNeumannPolya.GridEntry
public import HighDimensionalNeumannPolya.FiniteTraceInequalities

/-! Matching two (possibly different) integer partitions on the
same grid gives a contractive trace multiplier. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
variable {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : OrthonormalBasis ι ℂ H) (a c : ι → ℤ) (A : H →L[ℂ] H)

def gridBlock (n : ℤ) := basisDiag b (fun i => if a i = n then 1 else 0)

def matchingBlocks :=
  ∑ n ∈ Finset.univ.image a, gridBlock b a n * A * gridBlock b c n

theorem gridBlock_self (n : ℤ) : IsSelfAdjoint (gridBlock b a n) := basisDiag_self _ _

theorem gridBlock_entry (n : ℤ) (i j : ι) :
    gridEntry b (gridBlock b a n * A) i j =
      if a i = n then gridEntry b A i j else 0 := by
  by_cases hi : a i = n <;> simp [gridBlock,gridEntry_left,hi]

theorem matchingBlocks_entry (i j : ι) :
    gridEntry b (matchingBlocks b a c A) i j =
      if a i = c j then gridEntry b A i j else 0 := by
  rw [matchingBlocks,gridEntry_sum,Finset.sum_eq_single_of_mem (a i)
    (Finset.mem_image_of_mem a (Finset.mem_univ i))]
  · by_cases h : a i = c j
    · simp [gridBlock,gridEntry_left,gridEntry_right,h]
    · simp [gridBlock,gridEntry_left,gridEntry_right,h,Ne.symm h]
  · intro n _ hn
    simp [gridBlock,gridEntry_left,gridEntry_right,Ne.symm hn]

variable [FiniteDimensional ℂ H]

theorem gridBlock_hs_le (t : Finset ℤ) :
    (∑ n ∈ t, hilbertSchmidtNorm (gridBlock b a n * A)^2) ≤ hilbertSchmidtNorm A^2 := by
  simp_rw [gridEntry_hs b,gridBlock_entry]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : a i ∈ t
  · rw [Finset.sum_eq_single_of_mem (a i) h]
    · simp
    · intro n _ hn
      simp [Ne.symm hn]
  · rw [Finset.sum_eq_zero]
    · exact sq_nonneg _
    · intro n hn
      simp [show a i ≠ n by rintro rfl; contradiction]

theorem matchingBlocks_trace :
    traceNorm (matchingBlocks b a c A) ≤ traceNorm A := by
  let X := polarSquareFirstColumn A
  let Y := polarSquareSecondColumn A
  let t := Finset.univ.image a
  have hx := (gridBlock_hs_le b a X t).trans_eq (polarSquareFirstColumn_hilbertSchmidtNorm_sq A)
  have hy := (gridBlock_hs_le b c Y t).trans_eq (polarSquareSecondColumn_hilbertSchmidtNorm_sq A)
  have h (n : ℤ) : 2*traceNorm (gridBlock b a n * A * gridBlock b c n) ≤
      hilbertSchmidtNorm (gridBlock b a n * X)^2 + hilbertSchmidtNorm (gridBlock b c n * Y)^2 := by
    have he : gridBlock b a n * A * gridBlock b c n =
        (gridBlock b a n * X).comp (gridBlock b c n * Y).adjoint := by
      have hf : X * Y.adjoint = A := polarSquareFirstColumn_mul_second_adjoint A
      rw [ContinuousLinearMap.mul_def (gridBlock b c n) Y,ContinuousLinearMap.adjoint_comp,
        (gridBlock_self b c n).adjoint_eq]
      change _ = gridBlock b a n * X * (Y.adjoint * gridBlock b c n)
      rw [← hf]
      simp only [mul_assoc]
    rw [he]
    have hp := traceNorm_comp_hilbert (gridBlock b a n * X) (gridBlock b c n * Y).adjoint
    rw [hilbertSchmidtNorm_adjoint] at hp
    nlinarith only [hp,sq_nonneg (hilbertSchmidtNorm (gridBlock b a n * X) -
      hilbertSchmidtNorm (gridBlock b c n * Y))]
  apply (traceNorm_finiteSum _ _).trans
  have hs := Finset.sum_le_sum (s:=t) fun n _ => h n
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hs
  unfold t at hx hy hs
  linarith only [hx,hy,hs]

end HighDimensionalNeumannPolya
