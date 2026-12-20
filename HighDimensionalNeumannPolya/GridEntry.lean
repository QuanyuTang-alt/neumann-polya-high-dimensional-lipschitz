module

public import HighDimensionalNeumannPolya.BasisDiag
public import HighDimensionalNeumannPolya.GridFree

/-! Matrix entries, supports and squared Hilbert–Schmidt norms on a
finite momentum grid. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
variable {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : OrthonormalBasis ι ℂ H) (A B : H →L[ℂ] H)

def gridEntry (i j : ι) := ⟪b i,A (b j)⟫_ℂ

omit [CompleteSpace H] in
theorem gridEntry_ext {A B : H →L[ℂ] H} (he : ∀ i j, gridEntry b A i j = gridEntry b B i j) :
    A = B := by
  apply basis_ext b
  intro j
  apply b.repr.injective
  ext i : 1
  rw [b.repr_apply_apply,b.repr_apply_apply]
  exact he i j

omit [CompleteSpace H] in
theorem gridEntry_add (i j : ι) :
    gridEntry b (A+B) i j = gridEntry b A i j + gridEntry b B i j := by
  rw [gridEntry,add_apply,inner_add_right]
  rfl

omit [CompleteSpace H] in
theorem gridEntry_sub (i j : ι) :
    gridEntry b (A-B) i j = gridEntry b A i j - gridEntry b B i j := by
  rw [gridEntry,sub_apply,inner_sub_right]
  rfl

omit [CompleteSpace H] in
theorem gridEntry_sum {κ : Type} (s : Finset κ) (F : κ → H →L[ℂ] H) (i j : ι) :
    gridEntry b (∑ k ∈ s, F k) i j = ∑ k ∈ s, gridEntry b (F k) i j := by
  rw [gridEntry,sum_apply,inner_sum]
  rfl

theorem gridEntry_left (a : ι → ℝ) (i j : ι) :
    gridEntry b (basisDiag b a * A) i j = (a i : ℂ) * gridEntry b A i j :=
  basisDiag_inner b a _ _

omit [CompleteSpace H] in
theorem gridEntry_right (a : ι → ℝ) (i j : ι) :
    gridEntry b (A * basisDiag b a) i j = (a j : ℂ) * gridEntry b A i j := by
  rw [gridEntry,mul_apply_eq_comp,basisDiag_apply,map_smul,inner_smul_right]
  rfl

theorem gridEntry_adjoint (i j : ι) :
    gridEntry b A.adjoint i j = star (gridEntry b A j i) := by
  rw [gridEntry,gridEntry,ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

theorem gridEntry_hs [FiniteDimensional ℂ H] :
    hilbertSchmidtNorm A ^ 2 = ∑ j, ∑ i, ‖gridEntry b A i j‖^2 := by
  rw [finiteHS_sq_sum _ b]
  apply Finset.sum_congr rfl
  intro j _
  exact (b.sum_sq_norm_inner_right _).symm

def gridBracket (a : ι → ℝ) := basisDiag b a * A - A * basisDiag b a

theorem gridEntry_bracket (a : ι → ℝ) (i j : ι) :
    gridEntry b (gridBracket b A a) i j = ((a i - a j:ℝ):ℂ) * gridEntry b A i j := by
  rw [gridBracket,gridEntry_sub,gridEntry_left,gridEntry_right,Complex.ofReal_sub,sub_mul]

end HighDimensionalNeumannPolya
