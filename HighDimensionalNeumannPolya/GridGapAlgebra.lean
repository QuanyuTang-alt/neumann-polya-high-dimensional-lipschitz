module

public import HighDimensionalNeumannPolya.GridEntry

/-! An entrywise support condition is preserved by the two diagonal
actions and by adjunction. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

namespace GridGap

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem iff_zero : GridGap b y k g A ↔
    ∀ i j, |(y i-y j) k| < g → gridEntry b A i j = 0 := by
  unfold GridGap gridEntry
  constructor
  · intro h i j hlt
    exact Classical.byContradiction fun he => hlt.not_ge (h i j he)
  · intro h i j he
    exact le_of_not_gt fun hlt => he (h i j hlt)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem zero : GridGap b y k g (0 : H →L[ℂ] H) :=
  iff_zero.mpr (by simp [gridEntry])

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem add (ha : GridGap b y k g A) (hb : GridGap b y k g B) : GridGap b y k g (A+B) := by
  refine iff_zero.mpr (fun i j h => ?_)
  rw [gridEntry_add,iff_zero.mp ha i j h,iff_zero.mp hb i j h,add_zero]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem smul (ha : GridGap b y k g A) (z : ℂ) : GridGap b y k g (z • A) := by
  refine iff_zero.mpr (fun i j h => ?_)
  have he := iff_zero.mp ha i j h
  rw [gridEntry,smul_apply,inner_smul_right,show ⟪b i,A (b j)⟫_ℂ = 0 from he,mul_zero]

omit [FiniteDimensional ℂ H] in
theorem adjoint (ha : GridGap b y k g A) : GridGap b y k g A.adjoint := by
  refine iff_zero.mpr (fun i j h => ?_)
  have h' : |(y j-y i) k| < g := by rw [← neg_sub,PiLp.neg_apply,abs_neg]; exact h
  rw [gridEntry_adjoint,iff_zero.mp ha j i h',star_zero]

omit [FiniteDimensional ℂ H] in
theorem left (ha : GridGap b y k g A) (a : ι → ℝ) : GridGap b y k g (basisDiag b a * A) := by
  refine iff_zero.mpr (fun i j h => ?_)
  rw [gridEntry_left,iff_zero.mp ha i j h,mul_zero]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem right (ha : GridGap b y k g A) (a : ι → ℝ) : GridGap b y k g (A * basisDiag b a) := by
  refine iff_zero.mpr (fun i j h => ?_)
  rw [gridEntry_right,iff_zero.mp ha i j h,mul_zero]

omit [FiniteDimensional ℂ H] in
theorem bracket (ha : GridGap b y k g A) (a : ι → ℝ) : GridGap b y k g (gridBracket b A a) := by
  refine iff_zero.mpr (fun i j h => ?_)
  rw [gridEntry_bracket,iff_zero.mp ha i j h,mul_zero]

end GridGap
end HighDimensionalNeumannPolya
