module

public import HighDimensionalNeumannPolya.FiniteCommonSignMatrixLogBoundary
public import HighDimensionalNeumannPolya.SchattenOne
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-!
The genuine finite negative spectral count is antitone in the
self-adjoint operator order. The actual operator modulus brackets a
self-adjoint perturbation, giving a pointwise absolute count bound by
the ordered endpoint gap.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
theorem operator_real_inner_mono {A B : H →L[ℂ] H} (hAB : A ≤ B) (v : H) :
    (⟪v, A v⟫_ℂ).re ≤ (⟪v, B v⟫_ℂ).re := by
  have hp : (B - A).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hAB)
  have hh := hp.re_inner_nonneg_right v
  change 0 ≤ (⟪v, (B - A) v⟫_ℂ).re at hh
  simpa only [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] using hh

theorem operatorModulus_eq_cfcAbs (Y : H →L[ℂ] H) :
    operatorModulus Y = CFC.abs Y := rfl

theorem selfAdjoint_le_operatorModulus {Y : H →L[ℂ] H} (hY : IsSelfAdjoint Y) :
    Y ≤ operatorModulus Y := by
  rw [operatorModulus_eq_cfcAbs, ← sub_nonneg, CFC.abs_sub_self Y hY, two_smul]
  exact add_nonneg (CFC.negPart_nonneg Y) (CFC.negPart_nonneg Y)

theorem neg_operatorModulus_le_selfAdjoint {Y : H →L[ℂ] H}
    (hY : IsSelfAdjoint Y) : -operatorModulus Y ≤ Y := by
  rw [neg_le_iff_add_nonneg, operatorModulus_eq_cfcAbs, add_comm Y,
    CFC.abs_add_self Y hY, two_smul]
  exact add_nonneg (CFC.posPart_nonneg Y) (CFC.posPart_nonneg Y)

variable [FiniteDimensional ℂ H]

theorem norm_finiteMatrixTraceOperator_modulus (Y : TraceOperator H H) :
    ‖finiteMatrixTraceOperator (operatorModulus Y.operator)‖ = ‖Y‖ := by
  change (nuclearNorm (operatorModulus Y.operator)).toReal = (nuclearNorm Y.operator).toReal
  rw [nuclearNorm_modulus]

theorem finiteMatrixNegativeCount_le_finrank (A : H →L[ℂ] H) :
    finiteMatrixNegativeCount A ≤ Module.finrank ℂ H :=
  LinearMap.finrank_le_finrank_of_injective
    (positiveSpectralSubspace (-A)).subtype_injective

theorem finiteMatrixNegativeCount_antitone {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hAB : A ≤ B) :
    finiteMatrixNegativeCount B ≤ finiteMatrixNegativeCount A := by
  have hp : IsOperatorPositiveSubspace (-A) (positiveSpectralSubspace (-B)) := by
    intro v hv
    exact (isPositive_positiveSpectralSubspace (-B) hB.neg v hv).trans_le
      (operator_real_inner_mono (neg_le_neg hAB) v)
  exact LinearMap.finrank_le_finrank_of_injective
    (positive_projection_injective (-A) hA.neg (positiveSpectralSubspace (-B)) hp)

theorem finiteMatrixNegativeCount_perturbation_bracket
    {A Y : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hY : IsSelfAdjoint Y) :
    |(finiteMatrixNegativeCount (A - Y) : ℝ) - finiteMatrixNegativeCount A| ≤
      (finiteMatrixNegativeCount (A - operatorModulus Y) : ℝ) -
        finiteMatrixNegativeCount (A + operatorModulus Y) := by
  let M := operatorModulus Y
  have hM : IsSelfAdjoint M := operatorModulus_selfAdjoint Y
  have hM0 : 0 ≤ M := operatorModulus_nonneg Y
  have hylo : -M ≤ Y := neg_operatorModulus_le_selfAdjoint hY
  have hyhi : Y ≤ M := selfAdjoint_le_operatorModulus hY
  have h1 : A - M ≤ A - Y := sub_le_sub_left hyhi A
  have h2 : A - Y ≤ A + M := by
    simpa only [sub_neg_eq_add] using sub_le_sub_left hylo A
  have h3 : A - M ≤ A := sub_le_self A hM0
  have h4 : A ≤ A + M := le_add_of_nonneg_right hM0
  have hc1 := finiteMatrixNegativeCount_antitone (hA.sub hM) (hA.sub hY) h1
  have hc2 := finiteMatrixNegativeCount_antitone (hA.sub hY) (hA.add hM) h2
  have hc3 := finiteMatrixNegativeCount_antitone (hA.sub hM) hA h3
  have hc4 := finiteMatrixNegativeCount_antitone hA (hA.add hM) h4
  have hr1 : (finiteMatrixNegativeCount (A - Y) : ℝ) ≤
      finiteMatrixNegativeCount (A - M) := by exact_mod_cast hc1
  have hr2 : (finiteMatrixNegativeCount (A + M) : ℝ) ≤
      finiteMatrixNegativeCount (A - Y) := by exact_mod_cast hc2
  have hr3 : (finiteMatrixNegativeCount A : ℝ) ≤
      finiteMatrixNegativeCount (A - M) := by exact_mod_cast hc3
  have hr4 : (finiteMatrixNegativeCount (A + M) : ℝ) ≤
      finiteMatrixNegativeCount A := by exact_mod_cast hc4
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end HighDimensionalNeumannPolya
