module

public import HighDimensionalNeumannPolya.GridSandwich
public import HighDimensionalNeumannPolya.GridGapProduct

/-! A single far-entry bound on the underlying position matrix suffices
for all the endpoint multipliers. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem GridFarBound.mono (ha : GridFarBound b y g A m) (hm : m ≤ m') :
    GridFarBound b y g A m' := fun j => (ha j).trans hm

theorem GridFarBound.four (ha : GridFarBound b y g A m) (hg : 0 < g) :
    GridFarBound b y (4*g) A m := by
  intro j
  have he : farMask b (gridAxis y j) (4*g) A =
      farMask b (gridAxis y j) (4*g) (farMask b (gridAxis y j) g A) := by
    apply gridEntry_ext b
    intro a c
    rw [farMask_entry,farMask_entry,farMask_entry]
    split
    · rfl
    rename_i hh
    split
    · rename_i hn
      linarith only [coordBin_close hg hn,coordBin_far (show 0 < 4*g by positivity) hh,hg]
    · rfl
  rw [he]
  exact (farMask_hs_norm b _ _ _).trans (ha j)

theorem GridFarBound.sandwich {f h : ι → ℝ} (ha : GridFarBound b y g A m)
    (hr : 0 ≤ r) (hf : ∀ i, |f i| ≤ r) (hh : ∀ i, |h i| ≤ r) :
    GridFarBound b y g (gridSandwich b f h A) (r*(r*m)) := by
  intro j
  let Z := farMask b (gridAxis y j) g A
  have he : farMask b (gridAxis y j) g (gridSandwich b f h A) = gridSandwich b f h Z := by
    apply gridEntry_ext b
    intro i k
    simp only [gridSandwich,Z,gridEntry_right,gridEntry_left,farMask_entry]
    split <;> simp
  rw [he,gridSandwich]
  have hh₁ := (hilbertSchmidtNorm_comp_left_le (isHilbertSchmidt_of_finiteDimensional_domain Z)
    (basisDiag b f)).trans
      (mul_le_mul (basisDiag_norm b hr hf) (ha j) (hilbertSchmidtNorm_nonneg _) hr)
  exact (hilbertSchmidtNorm_comp_right_le (isHilbertSchmidt_of_finiteDimensional_domain _)
    (basisDiag b h)).trans
      (mul_le_mul (basisDiag_norm b hr hh) hh₁ (hilbertSchmidtNorm_nonneg _) hr)

end HighDimensionalNeumannPolya
