module

public import HighDimensionalNeumannPolya.GridRotationBlocks
public import HighDimensionalNeumannPolya.PrimaryRowLabels

/-! The rotation intertwines the weights before the trial numerator
is inserted, with the same physical frequency in each copy. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (qs : List (PrimaryAngularStep d))
  (i j : PrimarySlots qs.length)

def gridInput := basisDiag b (fun a => primaryInputVector qs (y a) 1 i)
def gridOutput := basisDiag b (primaryOutputWeight qs i ∘ y)
def gridInputTrial (Z : H →L[ℂ] H) := gridInput b y qs i * Z * gridInput b y qs i
def gridEndpointTrial (Z : H →L[ℂ] H) := gridOutput b y qs i * Z * gridOutput b y qs j
def gridTrial (Z : H →L[ℂ] H) :=
  gridRotated b y qs i j (gridEndpointTrial b y qs i j Z)

theorem primary_intertwine_weight (x : Point d) :
    primarySplittingMatrix qs x i j * primaryInputVector qs x 1 j =
    primaryOutputWeight qs i x * primarySplittingMatrix qs x i j := by
  have h := congrArg (fun M => M * primarySplittingMatrix qs x)
    (primarySplittingMatrix_conjugates qs x 1)
  simp only [Matrix.mul_assoc,primarySplittingMatrix_orthogonal_reverse,Matrix.mul_one] at h
  simpa only [Matrix.mul_diagonal,Matrix.diagonal_mul,primaryOutputWeight] using
    congrArg (fun M => M i j) h

theorem gridInput_output :
    gridRotationBlock b y qs i j * gridInput b y qs j =
    gridOutput b y qs i * gridRotationBlock b y qs i j := by
  simp only [gridRotationBlock,gridInput,gridOutput,basisDiag_mul,gridRotationEntry,
    Function.comp_apply,primary_intertwine_weight]

theorem gridInput_output_reverse :
    gridInput b y qs j * gridRotationBlock b y qs i j =
    gridRotationBlock b y qs i j * gridOutput b y qs i := by
  have h := gridInput_output b y qs i j
  unfold gridInput gridRotationBlock gridOutput at *
  rw [basisDiag_comm,basisDiag_comm b (gridRotationEntry y qs i j) (primaryOutputWeight qs i ∘ y)]
  exact h

theorem gridTrial_conjugate (Z : H →L[ℂ] H) :
    ∑ n, gridRotationBlock b y qs i n * gridInputTrial b y qs n Z *
      gridRotationBlock b y qs j n = gridTrial b y qs i j Z := by
  apply Finset.sum_congr rfl
  intro n _
  rw [gridInputTrial,gridEndpointTrial]
  let U := gridRotationBlock b y qs i n
  let V := gridRotationBlock b y qs j n
  let M := gridInput b y qs n
  change U * (M*Z*M) * V = _
  rw [show U * (M*Z*M) * V = (U*M)*Z*(M*V) by simp only [mul_assoc]]
  unfold U M V
  rw [gridInput_output,gridInput_output_reverse]
  simp only [mul_assoc,gridRotationBlock,gridOutput]
  rw [← mul_assoc,basisDiag_comm]
  simp only [mul_assoc]
  rw [basisDiag_comm b (gridRotationEntry y qs j n) (primaryOutputWeight qs j ∘ y)]

theorem gridInputTrial_main (Z : H →L[ℂ] H) :
    gridInputTrial b y qs (primaryCurrentSlot qs.length) Z = Z := by
  simp [gridInputTrial,gridInput,primaryInputVector_current]

end HighDimensionalNeumannPolya
