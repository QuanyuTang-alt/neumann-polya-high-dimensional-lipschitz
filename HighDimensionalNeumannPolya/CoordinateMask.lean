module

public import HighDimensionalNeumannPolya.CoordinateBlocks
public import HighDimensionalNeumannPolya.CoordinateBins

/-! A three-block cutoff on a chosen coordinate. The complementary
matrix vanishes whenever the displacement in that coordinate is
less than h. -/

@[expose] public noncomputable section
open NeumannProduct (Point)
namespace HighDimensionalNeumannPolya

variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ) (h : ℝ) (A : H →L[ℂ] H)

def binMatch (n : ℤ) :=
  matchingBlocks b (fun i => coordBin h (x i)) (fun i => coordBin h (x i)+n) A

def nearMask := ∑ n ∈ binOffsets, binMatch b x h A n
def farMask := A - nearMask b x h A

theorem binMatch_entry (n : ℤ) (i j : ι) :
    gridEntry b (binMatch b x h A n) i j =
      if coordBin h (x i) - coordBin h (x j) = n then gridEntry b A i j else 0 := by
  simp only [binMatch,matchingBlocks_entry,sub_eq_iff_eq_add,add_comm n]

theorem nearMask_entry (i j : ι) :
    gridEntry b (nearMask b x h A) i j =
      if coordBin h (x i) - coordBin h (x j) ∈ binOffsets then gridEntry b A i j else 0 := by
  rw [nearMask,gridEntry_sum]
  simp only [binMatch_entry,Finset.sum_ite_eq]

theorem farMask_entry (i j : ι) :
    gridEntry b (farMask b x h A) i j =
      if coordBin h (x i) - coordBin h (x j) ∈ binOffsets then 0 else gridEntry b A i j := by
  rw [farMask,gridEntry_sub,nearMask_entry]
  split <;> simp

variable {h} {y : ι → Point d} (k : Fin d)
theorem farMask_gap (hh : 0 < h) :
    GridGap b y k h (farMask b (fun i => y i k) h A) := by
  intro i j hij
  apply coordBin_far hh
  intro hn
  exact hij ((farMask_entry b (fun i => y i k) h A i j).trans (ite_eq_left hn))

variable [FiniteDimensional ℂ H]

theorem nearMask_trace : traceNorm (nearMask b x h A) ≤ 3*traceNorm A := by
  apply (traceNorm_finiteSum _ _).trans
  apply (Finset.sum_le_sum (fun n _ => matchingBlocks_trace b (fun i => coordBin h (x i))
    (fun i => coordBin h (x i)+n) A)).trans
  simp [binOffsets_card]

theorem farMask_trace : traceNorm (farMask b x h A) ≤ 4*traceNorm A := by
  apply (finiteTrace_sub A (nearMask b x h A)).trans
  linarith only [nearMask_trace b x (h:=h) A]

theorem farMask_hs :
    hilbertSchmidtNorm (farMask b x h A)^2 ≤ hilbertSchmidtNorm A^2 := by
  rw [gridEntry_hs b,gridEntry_hs b A]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  rw [farMask_entry]
  split
  · simp
  · exact le_rfl

end HighDimensionalNeumannPolya
