module

public import HighDimensionalNeumannPolya.RowLine

/-! Uniform common-sign count perturbation on the actual frozen law. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff
namespace HighDimensionalNeumannPolya

def rowCountConstant :=
  (exists_finiteMatrix_commonSign_inclusive_count_perturbation_average.{0}
    frozenBump_smooth (by norm_num : (0:ℝ)<1/4) frozenBump_one frozenBump_zero_one).choose

theorem rowCountConstant_pos : 0 < rowCountConstant :=
  (exists_finiteMatrix_commonSign_inclusive_count_perturbation_average.{0}
    frozenBump_smooth (by norm_num : (0:ℝ)<1/4) frozenBump_one frozenBump_zero_one).choose_spec.1

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {A : ℝ → H →L[ℂ] H} {δ b κ h σ : ℝ}

theorem RowLine.count (s : RowLine A δ b κ h σ) {Y : H →L[ℂ] H} (hy : IsSelfAdjoint Y)
    (q i : Bool) :
    (∫ x, |(finiteMatrixNegativeCountWithInclusion q (A x-Y) : ℝ) -
        finiteMatrixNegativeCountWithInclusion i (A x)| ∂densityLaw (frozenDensity δ b)) ≤
      rowCountConstant * lineDensityCost δ b κ h * traceNorm Y := by
  have hb := (exists_finiteMatrix_commonSign_inclusive_count_perturbation_average.{0}
    frozenBump_smooth (by norm_num : (0:ℝ)<1/4) frozenBump_one frozenBump_zero_one).choose_spec.2
  have hp := s.positive
  have he := hb H s.L 0 (IsSelfAdjoint.zero _) (finiteMatrixTraceOperator Y) hy
    1 κ h σ zero_lt_one s.slope s.height s.height_le s.sign (frozenDensity δ b)
    (frozenDensity_smooth _ _) (frozenDensity_compact hp _) (b-δ) (b+δ) (by linarith)
    (frozenDensity_endpoint hp _).1 (frozenDensity_endpoint hp _).2
    (fun x _ => frozenDensity_nonneg hp b x) (fun _ _ => s.analytic _)
    (fun _ _ => Eventually.of_forall fun x => by rw [s.real_axis]; exact s.self x)
    (fun _ _ _ _ => (s.analytic _).differentiableAt) s.lower q i
  simp only [Complex.ofReal_one, one_smul,sub_zero,s.real_axis, one_mul] at he
  rw [integral_frozen_window hp]
  refine he.trans_eq ?_
  change rowCountConstant * (κ*h)⁻¹ * traceNorm Y *
    scaledDensityDerivativeCost (fun x => (frozenDensity δ b x : ℂ)) 2 h = _
  rw [lineDensityCost]
  ring

end HighDimensionalNeumannPolya
