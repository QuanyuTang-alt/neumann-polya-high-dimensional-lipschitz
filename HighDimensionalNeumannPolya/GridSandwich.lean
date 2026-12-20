module

public import HighDimensionalNeumannPolya.GridDisplacement
public import HighDimensionalNeumannPolya.GridRotationBlocks

/-! Commutation of the two endpoint multipliers with displacement factors. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

section
variable (b : OrthonormalBasis ι ℂ H) (f h u v x : ι → ℝ) (A B : H →L[ℂ] H)
omit [CompleteSpace H] [FiniteDimensional ℂ H]

def gridSandwich := basisDiag b f * A * basisDiag b h

theorem gridSandwich_add : gridSandwich b f h (A+B) =
    gridSandwich b f h A + gridSandwich b f h B := by
  rw [gridSandwich,mul_add,add_mul]; rfl

theorem gridSandwich_sub : gridSandwich b f h (A-B) =
    gridSandwich b f h A - gridSandwich b f h B := by
  rw [gridSandwich,mul_sub,sub_mul]; rfl

theorem gridSandwich_smul (z : ℂ) : gridSandwich b f h (z • A) =
    z • gridSandwich b f h A := by
  simp only [gridSandwich,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp]

theorem gridSandwich_comp :
    gridSandwich b f h (gridSandwich b u v A) = gridSandwich b (f*u) (h*v) A := by
  unfold gridSandwich
  rw [← mul_assoc,← mul_assoc, mul_assoc _ (basisDiag b v), basisDiag_comm b v h,
    basisDiag_mul,basisDiag_mul]
  rfl

theorem gridSandwich_bracket : gridSandwich b f h (gridBracket b A x) =
    gridBracket b (gridSandwich b f h A) x := by
  simp only [gridSandwich,gridBracket,mul_sub,sub_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (basisDiag b f) (basisDiag b x),basisDiag_comm b f x,basisDiag_comm b x h]
  simp only [mul_assoc]

theorem gridSandwich_displacement (y : ι → Point d) :
    gridSandwich b f h (gridDisplacement b y A) =
      gridDisplacement b y (gridSandwich b f h A) := by
  unfold gridDisplacement
  simp only [gridSandwich,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact (gridSandwich_bracket _ _ _ _ _).trans (congrArg (fun Z =>
    gridBracket b Z (gridAxis y i)) (gridSandwich_bracket _ _ _ _ _))

theorem gridSandwich_gradient (y : ι → Point d) (V : Fin d → H →L[ℂ] H) :
    gridSandwich b f h (gridGradient b y V) =
      gridGradient b y (fun i => gridSandwich b f h (V i)) := by
  simp only [gridGradient,gridSandwich,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact gridSandwich_bracket _ _ _ _ _

theorem gridBracket_smul (z : ℂ) : gridBracket b (z • A) x = z • gridBracket b A x := by
  simp only [gridBracket,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp,smul_sub]

theorem gridBracket_mul : gridBracket b (A*B) x = gridBracket b A x * B + A * gridBracket b B x := by
  unfold gridBracket
  noncomm_ring

end
end HighDimensionalNeumannPolya
