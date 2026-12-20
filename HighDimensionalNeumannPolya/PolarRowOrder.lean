module

public import HighDimensionalNeumannPolya.PolarSquareColumns
public import HighDimensionalNeumannPolya.FiniteInclusiveSpectralCount
public import HighDimensionalNeumannPolya.FiniteNegativeCountOrder

/-! Polar domination of a rectangular form, including its kernels.
The order comparison applies at a spectral endpoint as well. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem polarSquareFirst_gram (A : H →L[ℂ] H) :
    (polarSquareFirstColumn A).comp (polarSquareFirstColumn A).adjoint =
      operatorModulus A.adjoint := by
  let X := polarSquareFirstColumn A
  let Y := polarSquareSecondColumn A
  have he : X * Y.adjoint = A := polarSquareFirstColumn_mul_second_adjoint A
  have hf : Y * X.adjoint = A.adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint he
    rwa [ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint] at h
  have hi : X.adjoint*X = Y.adjoint*Y :=
    (polarSquareFirstColumn_adjoint_comp_self A).trans
      (polarSquareSecondColumn_adjoint_comp_self A).symm
  unfold operatorModulus
  rw [ContinuousLinearMap.adjoint_adjoint]
  symm
  apply CFC.sqrt_unique
  · change X*X.adjoint * (X*X.adjoint) = A * A.adjoint
    rw [← hf,← he,mul_assoc X,← mul_assoc X.adjoint,hi]
    simp only [mul_assoc]
  · have h := ContinuousLinearMap.isPositive_adjoint_comp_self X.adjoint
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr h

theorem polarRow_abs_le (A : H →L[ℂ] H) (x y : H) :
    2 * |(⟪x,A y⟫_ℂ).re| ≤
      (⟪x,operatorModulus A.adjoint x⟫_ℂ).re + (⟪y,operatorModulus A y⟫_ℂ).re := by
  let X := polarSquareFirstColumn A
  let Y := polarSquareSecondColumn A
  have he : ⟪x,A y⟫_ℂ = ⟪X.adjoint x,Y.adjoint y⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun D : H →L[ℂ] H => ⟪x,D y⟫_ℂ)
      (polarSquareFirstColumn_mul_second_adjoint A).symm
  have hx : X.adjoint.adjoint.comp X.adjoint = operatorModulus A.adjoint := by
    rw [ContinuousLinearMap.adjoint_adjoint]
    exact polarSquareFirst_gram A
  have hy : Y.adjoint.adjoint.comp Y.adjoint = operatorModulus A := by
    rw [ContinuousLinearMap.adjoint_adjoint,
      show Y.adjoint = Y from (polarSquareSecondColumn_selfAdjoint A).adjoint_eq]
    exact polarSquareSecondColumn_square A
  rw [he,← hx,← hy,adjoint_comp_self_diagonal,adjoint_comp_self_diagonal]
  have hc := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) (X.adjoint x) (Y.adjoint y))
  nlinarith only [hc,sq_nonneg (‖X.adjoint x‖-‖Y.adjoint y‖)]

theorem operatorModulus_kill (A : H →L[ℂ] H) {x : H} (h : A x = 0) :
    operatorModulus A x = 0 := by
  rw [← norm_eq_zero,operatorModulus_apply_norm,h,norm_zero]

theorem finiteCount_inclusion_antitone [FiniteDimensional ℂ H] (q : Bool)
    {A B : H →L[ℂ] H} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (h : A ≤ B) :
    finiteMatrixNegativeCountWithInclusion q B ≤ finiteMatrixNegativeCountWithInclusion q A := by
  cases q
  · exact finiteMatrixNegativeCount_antitone ha hb h
  · have h1 := finiteMatrixInclusiveCount_add_opposite_strictCount A ha
    have h2 := finiteMatrixInclusiveCount_add_opposite_strictCount B hb
    have h3 := finiteMatrixNegativeCount_antitone hb.neg ha.neg (neg_le_neg h)
    omega

end HighDimensionalNeumannPolya
