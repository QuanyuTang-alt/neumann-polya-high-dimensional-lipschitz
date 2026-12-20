module

public import HighDimensionalNeumannPolya.FrozenDensityDerivative
public import HighDimensionalNeumannPolya.ParameterSlice

/-! The primary product law and the width of its auxiliary slices. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped NNReal
namespace HighDimensionalNeumannPolya
open ComplexNeumann
open NeumannProduct (Point)

variable {d : ℕ} {ε : ℝ≥0}

def primaryWidths (d : ℕ) (ε : ℝ≥0) (i : Fin d) := baseWidth ε i.val

def primaryLaw (d : ℕ) (ε : ℝ≥0) := frozenProductLaw (primaryWidths d ε)

def sliceWidth (d : ℕ) (ε : ℝ≥0) := (ε:ℝ) / ((d:ℝ)+1)^2 / 16

theorem primaryWidths_pos (hε : 0 < (ε:ℝ)) (i : Fin d) :
    0 < primaryWidths d ε i := baseWidth_pos hε _

theorem primaryLaw_probability (d : ℕ) (hε : 0 < (ε:ℝ)) :
    IsProbabilityMeasure (primaryLaw d ε) :=
  frozenProduct_probability (primaryWidths_pos hε)

theorem primaryLaw_box (d : ℕ) (hε : 0 < (ε:ℝ)) :
    ∀ᵐ r ∂primaryLaw d ε, ∀ i : Fin d, |r i| ≤ primaryWidths d ε i / 2 :=
  frozenProduct_ae (primaryWidths_pos hε)

theorem sliceWidth_pos (d : ℕ) (hε : 0 < (ε:ℝ)) : 0 < sliceWidth d ε := by
  unfold sliceWidth
  positivity

theorem sliceWidth_le (d : ℕ) (hε : (ε:ℝ) ≤ 1) : sliceWidth d ε ≤ 1 := by
  have h : (ε:ℝ) / ((d:ℝ)+1)^2 ≤ (ε:ℝ) :=
    div_le_self ε.coe_nonneg (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) d]))
  unfold sliceWidth
  linarith only [hε,h]

theorem sliceWidth_small (ε : ℝ≥0) (i : Fin d) :
    sliceWidth d ε ≤ primaryWidths d ε i / 8 := by
  unfold sliceWidth primaryWidths baseWidth decayWeight
  rw [mul_one_div]
  have hi : (i.val:ℝ) ≤ d := by exact_mod_cast i.isLt.le
  have hs := div_le_div_of_nonneg_left ε.coe_nonneg
    (show 0 < ((i.val:ℝ)+1)^2 by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_left hi 1) 2)
  linarith only [hs]

theorem primaryWidths_norm (hε : (ε:ℝ) ≤ 1) {r : Point d}
    (hr : ∀ i, |r i| ≤ primaryWidths d ε i) : ‖r‖ ≤ 1 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  calc
    ‖r‖ = ‖∑ i, b.repr r i • b i‖ := congrArg norm (b.sum_repr r).symm
    _ ≤ ∑ i : Fin d, primaryWidths d ε i := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs]
      exact hr i
    _ = (ε:ℝ) * (∑ i : Fin d, decayWeight i.val) / 2 := by
      simp only [primaryWidths, baseWidth, Finset.sum_div, Finset.mul_sum]
    _ ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (sum_decayWeight_le_two d) ε.coe_nonneg
      linarith only [hε,h]

theorem ParameterSlice.projection_bound (s : ParameterSlice d 24) (y : Point d) :
    ‖s.project y‖ ≤ ‖y‖ + ‖s.r‖ := by
  have hn : ‖s.ζ.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _
    zero_le_one fun x => by simp
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans (norm_add_le _ _)

end HighDimensionalNeumannPolya
