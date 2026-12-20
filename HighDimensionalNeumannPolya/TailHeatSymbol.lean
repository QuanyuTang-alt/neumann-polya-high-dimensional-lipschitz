module

public import HighDimensionalNeumannPolya.TailExponential
public import HighDimensionalNeumannPolya.LocalizedMultiplierTrace
public import HighDimensionalNeumannPolya.HeatPositionSymbol

/-! The cutoff multiplier has total squared mass bounded by a
constant depending on heat time, times the unit-volume Weyl term. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {q : ℝ} {Ω : Opens (Point d)}
namespace TailHeat
variable {b s r x t : ℝ}

theorem Y_meas (b : ℝ) : Measurable (Y b) := by
  unfold Y
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop)
    measurable_const

def symbol (d : ℕ) (hb : 0 < b) : BoundedSymbol (Point d) where
  symbol ξ := Y b (-shellX d 0 ξ)
  measurable := Complex.continuous_ofReal.measurable.comp
    ((Y_meas b).comp (continuous_shellX d 0).neg.measurable)
  bound := 1
  norm_le ξ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Y_mem hb _).1]
    exact (Y_mem hb _).2

def cost (b : ℝ) := 4 * polynomialExpConstant 0 * Real.exp (cutoff b)

theorem cost_pos (b : ℝ) : 0 < cost b :=
  mul_pos (mul_pos (by norm_num) (polynomialExpConstant_pos _)) (Real.exp_pos _)

theorem Y_major (hb : 0 < b) (ξ : Point d) :
    ‖(symbol d hb).symbol ξ‖ ^ 2 ≤ positiveShellProfile 0 0 (shellX d (cutoff b) ξ) := by
  by_cases he : -shellX d 0 ξ < cutoff b
  · have h : 0 < shellX d (cutoff b) ξ := by
      unfold shellX at he ⊢
      linarith
    rw [positiveShellProfile,indicator_of_mem h,pow_zero]
    exact pow_le_one₀ (norm_nonneg _) ((symbol d hb).norm_le ξ)
  simp only [symbol,Y,ite_eq_right he,Complex.ofReal_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  exact positiveShellProfile_nonneg _ _ _

theorem Y_integrable (d : ℕ) (hb : 0 < b) :
    Integrable (fun ξ => ‖(symbol d hb).symbol ξ‖^2) := by
  apply (integrable_positiveShellProfile (d:=d) (t:=cutoff b) (s:=0) le_rfl 0).mono'
    ((symbol d hb).measurable.norm.pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact Y_major hb ξ

theorem Y_mass (hd : 4 ≤ d) (hb : 0 < b) :
    (∫ ξ, ‖(symbol d hb).symbol ξ‖^2) ≤ cost b * unitWeyl d := by
  refine (integral_mono (Y_integrable d hb) (integrable_positiveShellProfile le_rfl 0)
    (Y_major hb)).trans ?_
  apply (div_le_iff₀ (unitWeyl_pos (d:=d) (by omega))).mp
  simpa only [neg_zero,zero_div,Real.exp_zero,mul_one,cost,unitWeyl,positiveShellProfile] using!
    normalized_shellTailMoment_le hd (show 0 ≤ cutoff b by unfold cutoff;positivity) le_rfl 0

end TailHeat
end HighDimensionalNeumannPolya
