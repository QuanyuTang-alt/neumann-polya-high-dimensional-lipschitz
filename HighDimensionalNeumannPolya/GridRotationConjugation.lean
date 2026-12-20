module

public import HighDimensionalNeumannPolya.GridRotationBlocks
public import HighDimensionalNeumannPolya.RowEntryOperations
public import HighDimensionalNeumannPolya.CountIntegration

/-! Conjugation by the block operator on the common grid, preserving
both strict and endpoint-inclusive inertia. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (b : OrthonormalBasis ι ℂ H) (y : ι → Point d)
  (qs : List (PrimaryAngularStep d))

def gridRotation := table (gridRotationBlock b y qs)

variable (i j : PrimarySlots qs.length)

theorem gridRotation_entry :
    rowEntry (gridRotation b y qs) i j = gridRotationBlock b y qs i j :=
  rowEntry_table _ _ _

theorem gridRotation_adjoint :
    rowEntry (gridRotation b y qs).adjoint i j = gridRotationBlock b y qs j i := by
  rw [← rowEntry_adjoint,gridRotation_entry]
  exact (basisDiag_self b _).adjoint_eq

theorem gridRotation_unit : IsUnit (gridRotation b y qs).adjoint := by
  let U := gridRotation b y qs
  have h₁ : U.adjoint * U = 1 := by
    apply rowEntry_ext
    intro a c
    simp only [U,rowEntry_mul,gridRotation_entry,gridRotation_adjoint,rowEntry_one]
    exact gridRotation_cross_reverse b y qs a c
  have h₂ : U * U.adjoint = 1 := by
    apply rowEntry_ext
    intro a c
    simp only [U,rowEntry_mul,gridRotation_entry,gridRotation_adjoint,rowEntry_one]
    exact gridRotation_cross b y qs a c
  exact ⟨⟨U.adjoint,U,h₁,h₂⟩,rfl⟩

def gridRotatedDiagonal (D : PrimarySlots qs.length → H →L[ℂ] H) :=
  gridRotation b y qs * finiteHilbertDiagonal
    (E:=fun _ : PrimarySlots qs.length => H) (F:=fun _ => H) D * (gridRotation b y qs).adjoint

theorem gridRotatedDiagonal_entry (D : PrimarySlots qs.length → H →L[ℂ] H) :
    rowEntry (gridRotatedDiagonal b y qs D) i j =
      ∑ n, gridRotationBlock b y qs i n * D n * gridRotationBlock b y qs j n := by
  rw [gridRotatedDiagonal,rowEntry_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [rowEntry_mul,gridRotation_adjoint]
  simp only [rowEntry_diagonal,gridRotation_entry,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte]

theorem gridRotatedDiagonal_free (a : ι → ℝ) :
    rowEntry (gridRotatedDiagonal b y qs (fun _ => basisDiag b a)) i j =
      if i=j then basisDiag b a else 0 := by
  rw [gridRotatedDiagonal_entry]
  have he (n : PrimarySlots qs.length) :
      gridRotationBlock b y qs i n * basisDiag b a =
        basisDiag b a * gridRotationBlock b y qs i n := basisDiag_comm b _ _
  simp_rw [he,mul_assoc]
  rw [← Finset.mul_sum,gridRotation_cross]
  split <;> simp

theorem gridRotatedDiagonal_count [FiniteDimensional ℂ H]
    (D : PrimarySlots qs.length → H →L[ℂ] H) (hd : ∀ n, IsSelfAdjoint (D n)) (f : Bool) :
    negRealCount f (gridRotatedDiagonal b y qs D) = ∑ n, negRealCount f (D n) := by
  let T := finiteHilbertDiagonal (E:=fun _ : PrimarySlots qs.length => H) (F:=fun _ => H) D
  have h := finiteMatrixNegativeCountWithInclusion_invertible_congruence
    f T _ (finiteHilbertDiagonal_selfAdjoint D hd) (gridRotation_unit b y qs)
  rw [ContinuousLinearMap.adjoint_adjoint] at h
  unfold negRealCount gridRotatedDiagonal
  rw [h,← Nat.cast_sum]
  cases f
  · exact congrArg Nat.cast (finiteMatrixNegativeCount_finiteHilbertDiagonal D hd)
  · exact congrArg Nat.cast (finiteInclusiveBlockCount D hd)

end HighDimensionalNeumannPolya
