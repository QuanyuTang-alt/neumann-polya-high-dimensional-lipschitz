module

public import HighDimensionalNeumannPolya.GridSandwich
public import HighDimensionalNeumannPolya.OriginalCutoffNumerator

/-! The sampled numerator with the same coefficient and sign conventions
as the spatially cut off trial on the whole Fourier space. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

section
variable (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (u v z : ι → ℝ)
  (P Q : H →L[ℂ] H) (R : Fin d → H →L[ℂ] H)

def gridRemainder :=
  gridDisplacement b y P +
    (2 : ℂ) • (Complex.I • gridGradient b y R - Q)

def gridNumerator :=
  threeWeightNumerator P (basisDiag b u) (basisDiag b v) (basisDiag b z)
    (gridSandwich b u u (gridRemainder b y P Q R))

omit [FiniteDimensional ℂ H] in
theorem gridNumerator_self (hp : IsSelfAdjoint P) (hq : IsSelfAdjoint Q)
    (hr : ∀ i, IsSelfAdjoint (R i)) : IsSelfAdjoint (gridNumerator b y u v z P Q R) := by
  apply threeWeightNumerator_selfAdjoint hp (basisDiag_self _ _) (basisDiag_self _ _)
    (basisDiag_self _ _)
  apply IsSelfAdjoint.conjugate_self _ (basisDiag_self _ _)
  apply IsSelfAdjoint.add
  · apply isSelfAdjoint_sum
    intro i _
    change IsSelfAdjoint (_ * (_ * P - P * _) - (_ * P - P * _) * _)
    rw [isSelfAdjoint_iff]
    simp only [star_sub,star_mul,(basisDiag_self b _).star_eq,hp.star_eq]
    noncomm_ring
  · apply IsSelfAdjoint.smul (show IsSelfAdjoint (2 : ℂ) by simp)
    apply IsSelfAdjoint.sub _ hq
    rw [gridGradient,Finset.smul_sum]
    exact isSelfAdjoint_sum _ (fun i _ => imaginary_operator_commutator_selfAdjoint
      (basisDiag_self _ _) (hr i))

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridNumerator_expand (a c : ι → ℝ) :
    gridSandwich b a c (gridNumerator b y u v z P Q R) =
      gridSandwich b (a*v) (c*u) P + gridSandwich b (a*u) (c*v) P -
        gridSandwich b (a*u) (c*u) (P * basisDiag b z * P) +
        (gridDisplacement b y (gridSandwich b (a*u) (c*u) P) +
          (2 : ℂ) • (Complex.I •
            gridGradient b y (fun i => gridSandwich b (a*u) (c*u) (R i)) -
            gridSandwich b (a*u) (c*u) Q)) := by
  have he : gridNumerator b y u v z P Q R =
      gridSandwich b v u P + gridSandwich b u v P -
        gridSandwich b u u (P * basisDiag b z * P) +
        gridSandwich b u u (gridRemainder b y P Q R) := by
    simp only [gridNumerator,threeWeightNumerator,gridSandwich,mul_assoc]
  rw [he]
  simp only [gridSandwich_add,gridSandwich_sub,gridSandwich_comp,gridRemainder,
    gridSandwich_displacement,gridSandwich_smul,gridSandwich_gradient]

end
end HighDimensionalNeumannPolya
