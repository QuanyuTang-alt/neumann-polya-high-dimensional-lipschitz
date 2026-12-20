module

public import HighDimensionalNeumannPolya.SchattenOne
public import HighDimensionalNeumannPolya.HilbertSchmidtNorm
public import HighDimensionalNeumannPolya.FiniteNuclearTrace

/-!
The two genuine polar square-root columns of a rectangular interaction.
Their Gram operators are its modulus. Their squared Hilbert--Schmidt
norms equal its nuclear norm, and their squared Schatten-four norms
equal its Hilbert--Schmidt norm.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K]

theorem modulusSupport_eq_orthogonal_ker (A : H →L[ℂ] K) :
    modulusSupport A = (operatorModulus A).kerᗮ := by
  rw [ContinuousLinearMap.orthogonal_ker, (operatorModulus_selfAdjoint A).adjoint_eq]
  rfl

theorem nonnegative_sqrt_apply_eq_zero_of_apply_eq_zero
    (M : H →L[ℂ] H) (hM : 0 ≤ M) {x : H} (hx : M x = 0) :
    CFC.sqrt M x = 0 := by
  have he := nonnegative_diagonal_eq_sqrt_norm_sq M hM x
  rw [hx, inner_zero_right, Complex.zero_re] at he
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (CFC.sqrt M x)]

theorem modulus_sqrt_mem_support (A : H →L[ℂ] K) (x : H) :
    CFC.sqrt (operatorModulus A) x ∈ modulusSupport A := by
  rw [modulusSupport_eq_orthogonal_ker]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  have hz := nonnegative_sqrt_apply_eq_zero_of_apply_eq_zero (operatorModulus A)
    (operatorModulus_nonneg A) (show operatorModulus A y = 0 from hy)
  have hs := (CFC.sqrt_nonneg (operatorModulus A)).isSelfAdjoint
  rw [← hs.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hz, inner_zero_left]

def modulusRootToSupport (A : H →L[ℂ] K) : H →L[ℂ] modulusSupport A :=
  (CFC.sqrt (operatorModulus A)).codRestrict _ (modulus_sqrt_mem_support A)

def polarSquareFirstColumn (A : H →L[ℂ] K) : H →L[ℂ] K :=
  (polarIsometry A).toContinuousLinearMap.comp (modulusRootToSupport A)

def polarSquareSecondColumn (A : H →L[ℂ] K) : H →L[ℂ] H :=
  CFC.sqrt (operatorModulus A)

theorem polarSquareFirstColumn_eq (A : H →L[ℂ] K) :
    polarSquareFirstColumn A = (polarFactor A).comp (polarSquareSecondColumn A) := by
  ext x
  change polarIsometry A (modulusRootToSupport A x) =
    polarIsometry A ((modulusSupport A).orthogonalProjectionOnto
      ((modulusRootToSupport A x : modulusSupport A) : H))
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem polarSquareSecondColumn_selfAdjoint (A : H →L[ℂ] K) :
    IsSelfAdjoint (polarSquareSecondColumn A) :=
  (CFC.sqrt_nonneg _).isSelfAdjoint

theorem polarSquareSecondColumn_square (A : H →L[ℂ] K) :
    polarSquareSecondColumn A * polarSquareSecondColumn A = operatorModulus A :=
  CFC.sqrt_mul_sqrt_self _ (operatorModulus_nonneg A)

theorem polarSquareFirstColumn_mul_second_adjoint (A : H →L[ℂ] K) :
    (polarSquareFirstColumn A).comp (polarSquareSecondColumn A).adjoint = A := by
  rw [polarSquareFirstColumn_eq, (polarSquareSecondColumn_selfAdjoint A).adjoint_eq,
    ContinuousLinearMap.comp_assoc]
  change (polarFactor A).comp
    (polarSquareSecondColumn A * polarSquareSecondColumn A) = A
  rw [polarSquareSecondColumn_square, polarFactor_modulus]

theorem polarSquareFirstColumn_adjoint_comp_self (A : H →L[ℂ] K) :
    (polarSquareFirstColumn A).adjoint.comp (polarSquareFirstColumn A) =
      operatorModulus A := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change ⟪polarIsometry A (modulusRootToSupport A y),
    polarIsometry A (modulusRootToSupport A x)⟫_ℂ = _
  rw [LinearIsometry.inner_map_map]
  change ⟪CFC.sqrt (operatorModulus A) y, CFC.sqrt (operatorModulus A) x⟫_ℂ = _
  conv_rhs =>
    rw [nonnegative_eq_sqrt_adjoint_comp_sqrt (operatorModulus A) (operatorModulus_nonneg A)]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

theorem polarSquareSecondColumn_adjoint_comp_self (A : H →L[ℂ] K) :
    (polarSquareSecondColumn A).adjoint.comp (polarSquareSecondColumn A) =
      operatorModulus A := by
  rw [(polarSquareSecondColumn_selfAdjoint A).adjoint_eq]
  exact polarSquareSecondColumn_square A

theorem polarSquareFirstColumn_hilbertSchmidtSq (A : H →L[ℂ] K) [SeparableSpace H] :
    hilbertSchmidtSq (polarSquareFirstColumn A) = nuclearNorm A := by
  rw [← positiveTrace_adjoint_comp_self, polarSquareFirstColumn_adjoint_comp_self,
    ← nonnegative_nuclearNorm_eq_positiveTrace_all (operatorModulus_nonneg A),
    nuclearNorm_modulus]

theorem polarSquareSecondColumn_hilbertSchmidtSq (A : H →L[ℂ] K) [SeparableSpace H] :
    hilbertSchmidtSq (polarSquareSecondColumn A) = nuclearNorm A := by
  rw [← positiveTrace_adjoint_comp_self, polarSquareSecondColumn_adjoint_comp_self,
    ← nonnegative_nuclearNorm_eq_positiveTrace_all (operatorModulus_nonneg A),
    nuclearNorm_modulus]

theorem polarSquareFirstColumn_hilbertSchmidtNorm_sq
    (A : H →L[ℂ] K) [SeparableSpace H] :
    hilbertSchmidtNorm (polarSquareFirstColumn A) ^ 2 = traceNorm A := by
  rw [hilbertSchmidtNorm_sq, polarSquareFirstColumn_hilbertSchmidtSq]
  rfl

theorem polarSquareSecondColumn_hilbertSchmidtNorm_sq
    (A : H →L[ℂ] K) [SeparableSpace H] :
    hilbertSchmidtNorm (polarSquareSecondColumn A) ^ 2 = traceNorm A := by
  rw [hilbertSchmidtNorm_sq, polarSquareSecondColumn_hilbertSchmidtSq]
  rfl

def schattenFourSquared (A : H →L[ℂ] K) : ℝ :=
  hilbertSchmidtNorm (A.adjoint.comp A)

theorem operatorModulus_hilbertSchmidtSq (A : H →L[ℂ] K) :
    hilbertSchmidtSq (operatorModulus A) = hilbertSchmidtSq A := by
  unfold hilbertSchmidtSq
  simp only [operatorModulus_apply_norm]

theorem polarSquareFirstColumn_schattenFourSquared (A : H →L[ℂ] K) :
    schattenFourSquared (polarSquareFirstColumn A) = hilbertSchmidtNorm A := by
  rw [schattenFourSquared, polarSquareFirstColumn_adjoint_comp_self,
    hilbertSchmidtNorm, operatorModulus_hilbertSchmidtSq]
  rfl

theorem polarSquareSecondColumn_schattenFourSquared (A : H →L[ℂ] K) :
    schattenFourSquared (polarSquareSecondColumn A) = hilbertSchmidtNorm A := by
  rw [schattenFourSquared, polarSquareSecondColumn_adjoint_comp_self,
    hilbertSchmidtNorm, operatorModulus_hilbertSchmidtSq]
  rfl

end HighDimensionalNeumannPolya
