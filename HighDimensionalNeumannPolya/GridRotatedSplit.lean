module

public import HighDimensionalNeumannPolya.GridRotationBlocks

/-! An off-diagonal block is a sum over the columns actually used in
its row. The trace charge still records the individual coordinates
which occur in the factors. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

def rotationBlockCharge (qs : List (PrimaryAngularStep d)) (i : PrimarySlots qs.length)
    (s : PrimaryRotationFactor d → ℝ) :=
  ∑ n ∈ primaryRowColumns qs.length i, rotationRowCharge qs i n s

def rotationBlockSize (qs : List (PrimaryAngularStep d)) (i : PrimarySlots qs.length) : ℝ :=
  ((primaryRowStage qs.length i:ℝ) + 1) * (primaryRowStage qs.length i:ℝ)

theorem GridSplit.rotated {s : PrimaryRotationFactor d → ℝ}
    (h : ∀ q, GridSplit b y g (gridBracket b A (primaryRotationFactorValue q ∘ y)) (s q) r m)
    (hr : 0 ≤ r) (hm : 0 ≤ m)
    (qs : List (PrimaryAngularStep d)) {i j : PrimarySlots qs.length} (hij : i ≠ j) :
    GridSplit b y g (gridRotated b y qs i j A)
      (rotationBlockCharge qs i s) (rotationBlockSize qs i * r) (rotationBlockSize qs i * m) := by
  rw [gridRotated_off b y qs i j A hij]
  have hh := GridSplit.sum (primaryRowColumns qs.length i) fun n _ =>
    (GridSplit.rotationEntry h hr hm qs i n).right (a:=gridRotationEntry y qs j n)
      (fun a => primarySplittingMatrix_entry_norm_le qs (y a) j n)
  simpa only [Finset.sum_const,nsmul_eq_mul,primaryRowColumns_card,Nat.cast_add,Nat.cast_one,
    rotationBlockSize,rotationBlockCharge,gridRotationBlock,mul_assoc] using hh

theorem rotationRowCharge_bound (qs : List (PrimaryAngularStep d)) (i n : PrimarySlots qs.length)
    (s : PrimaryRotationFactor d → ℝ) (hr : 0 ≤ r) (hs : ∀ q, s q ≤ r) :
    rotationRowCharge qs i n s ≤ primaryRowStage qs.length i * r := by
  cases he : primarySplittingRowFactors qs i n with
  | none =>
    simp only [rotationRowCharge,he,Option.getD_none,List.map_nil,List.sum_nil]
    positivity
  | some fs =>
    have hl := Nat.cast_le (α:=ℝ) |>.mpr (primarySplittingRowFactors_length_le qs i n fs he)
    simp only [rotationRowCharge,he,Option.getD_some]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hr)
    clear he hl
    induction fs with
    | nil => simp
    | cons q fs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [hs q,ih]

theorem rotationBlockCharge_bound (qs : List (PrimaryAngularStep d)) (i : PrimarySlots qs.length)
    (s : PrimaryRotationFactor d → ℝ) (hr : 0 ≤ r) (hs : ∀ q, s q ≤ r) :
    rotationBlockCharge qs i s ≤ rotationBlockSize qs i * r := by
  refine (Finset.sum_le_sum (s:=primaryRowColumns qs.length i)
    (fun n _ => rotationRowCharge_bound qs i n s hr hs)).trans_eq ?_
  simp [rotationBlockSize,primaryRowColumns_card,mul_assoc]

end HighDimensionalNeumannPolya
