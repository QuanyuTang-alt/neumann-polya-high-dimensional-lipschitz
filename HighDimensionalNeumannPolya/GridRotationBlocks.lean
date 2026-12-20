module

public import HighDimensionalNeumannPolya.GridRotationProduct

/-! The common finite momentum grid intertwines the scalar orthogonal
matrices with a block operator on the direct sum of its copies. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

section
variable (b : OrthonormalBasis ι ℂ H) (y : ι → Point d)
  (qs : List (PrimaryAngularStep d)) (i j : PrimarySlots qs.length)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem basisDiag_sum {α : Type} (t : Finset α) (u : α → ι → ℝ) :
    (∑ k ∈ t, basisDiag b (u k)) = basisDiag b (fun a => ∑ k ∈ t, u k a) := by
  apply basis_ext b
  intro a
  simp only [sum_apply,basisDiag_apply,Complex.ofReal_sum,Finset.sum_smul]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem basisDiag_comm (u v : ι → ℝ) : basisDiag b u * basisDiag b v =
    basisDiag b v * basisDiag b u := by
  rw [basisDiag_mul,basisDiag_mul]
  congr 1
  ext
  rw [mul_comm]

def gridRotationBlock := basisDiag b (gridRotationEntry y qs i j)

def gridRotated (A : H →L[ℂ] H) :=
  ∑ n, gridRotationBlock b y qs i n * A * gridRotationBlock b y qs j n

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridRotation_cross :
    ∑ n, gridRotationBlock b y qs i n * gridRotationBlock b y qs j n =
      if i = j then 1 else 0 := by
  have he (a : ι) : ∑ n, gridRotationEntry y qs i n a * gridRotationEntry y qs j n a =
      if i = j then 1 else 0 := by
    have ht := congrArg (fun M => M i j) (primarySplittingMatrix_orthogonal qs (y a))
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,gridRotationEntry] using ht
  simp only [gridRotationBlock,basisDiag_mul,basisDiag_sum,he]
  split <;> simp

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridRotation_cross_reverse :
    ∑ n, gridRotationBlock b y qs n i * gridRotationBlock b y qs n j =
      if i = j then 1 else 0 := by
  have he (a : ι) : ∑ n, gridRotationEntry y qs n i a * gridRotationEntry y qs n j a =
      if i = j then 1 else 0 := by
    have ht := congrArg (fun M => M i j) (primarySplittingMatrix_orthogonal_reverse qs (y a))
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,gridRotationEntry] using ht
  simp only [gridRotationBlock,basisDiag_mul,basisDiag_sum,he]
  split <;> simp

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridRotation_zero (hj : j ∉ primaryRowColumns qs.length i) :
    gridRotationBlock b y qs i j = 0 := by
  have he : gridRotationEntry y qs i j = fun _ => 0 := funext fun a =>
    primarySplittingMatrix_zero_off_rowColumns qs (y a) i j hj
  rw [gridRotationBlock,he,basisDiag_zero]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridRotated_off (A : H →L[ℂ] H) (hij : i ≠ j) :
    gridRotated b y qs i j A = ∑ n ∈ primaryRowColumns qs.length i,
      gridBracket b A (gridRotationEntry y qs i n) * gridRotationBlock b y qs j n := by
  have ht := gridRotation_cross b y qs i j
  rw [ite_eq_right hij] at ht
  have hf : (∑ n ∈ primaryRowColumns qs.length i,
      gridBracket b A (gridRotationEntry y qs i n) * gridRotationBlock b y qs j n) =
      ∑ n, gridBracket b A (gridRotationEntry y qs i n) * gridRotationBlock b y qs j n := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro n _ hn
    have h₀ : basisDiag b (gridRotationEntry y qs i n) = 0 := gridRotation_zero b y qs i n hn
    rw [gridBracket,h₀,zero_mul,mul_zero,sub_self,zero_mul]
  rw [hf]
  unfold gridRotationBlock at ht
  simp only [gridBracket,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,ht,
    mul_zero,sub_zero,gridRotated,gridRotationBlock]

end

end HighDimensionalNeumannPolya
