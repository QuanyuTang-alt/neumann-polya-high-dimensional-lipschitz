module

public import HighDimensionalNeumannPolya.TailHeatScalar
public import HighDimensionalNeumannPolya.TailHeatSymbol
public import HighDimensionalNeumannPolya.EdgeMomentum
public import HighDimensionalNeumannPolya.WeightedEdgeHeat

/-! Compare the compact multiplier in a translated shell to the
heat symbol of the displacement, including zero displacement. -/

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

theorem deficit (r : ℝ) :
    min (r^2) 1 ≤ 8 * (1-Real.exp (-(1/4)*r^2)) := by
  have hn : 0 ≤ min (r^2) 1 := le_min (sq_nonneg _) zero_le_one
  have h := heatDeficit_lower_on_unitInterval (show 0 ≤ min (r^2) 1 / 4 by positivity)
    (by linarith only [min_le_right (r^2) (1:ℝ)])
  have he := Real.exp_le_exp.mpr (show -(1/4)*r^2 ≤ -(min (r^2) 1 / 4) by
    linarith only [min_le_left (r^2) (1:ℝ)])
  linarith only [h,he]

theorem direction_le (v : Point d) : ‖momentumDirection v‖ ≤ 1 := by
  rcases (momentumLength_nonneg v).eq_or_lt with h|h
  · simp [momentumDirection,← h]
  exact (norm_momentumDirection h).le

theorem shift (ξ v : Point d) :
    -shellX d 0 (ξ+v) = momentumLength v ^2 +
      2 * momentumLength v * ⟪physicalMomentum ξ,momentumDirection v⟫_ℝ - shellX d 0 ξ := by
  rcases (momentumLength_nonneg v).eq_or_lt with h|h
  · have he := (momentumLength_eq_zero_iff v).mp h.symm
    rw [← h,he,add_zero]
    ring
  linarith only [shellX_displacement_direction 0 ξ h]

def factor (b : ℝ) (v : Point d) := 640*b*(1-heatSymbol (1/4) v)

theorem factor_nonneg (hb : 0 < b) (v : Point d) : 0 ≤ factor b v :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (heatSymbol_le_one _ _))

theorem approx (hb : 0 < b) (hb' : b ≤ 1) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (t : ℝ) :
    (Y b (r^2+2*r*t-x)-Real.exp (-(b*r^2)))^2 ≤
      640*b*(1-Real.exp (-(1/4)*r^2))*(1+x^2+t^2) := by
  have he : (Y b (r^2+2*r*t-x)-Real.exp (-(b*r^2)))^2 ≤
      80*b*(1+x^2+t^2)*min (r^2) 1 := by
    rcases le_total r 1 with h|h
    · rw [min_eq_left (by nlinarith : r^2 ≤ 1)]
      exact small hb hb' hr h hx t
    rw [min_eq_right (by nlinarith : 1 ≤ r^2),mul_one]
    exact large hb hb' r x t
  exact he.trans ((mul_le_mul_of_nonneg_left (deficit r) (by positivity)).trans_eq (by ring))

def error (b : ℝ≥0) (ξ η : Point d) : ℝ :=
  positiveShell d 0 ξ * (Y b (-shellX d 0 η) - heatSymbol b (ξ-η))^2

def weight (e ξ : Point d) := positiveShell d 0 ξ + positiveShell d 0 ξ^3 +
  ‖(sharpRootSymbol d).symbol ξ‖ ^ 2 * |⟪physicalMomentum ξ,e⟫_ℝ| ^ 2

theorem error_shift {b : ℝ≥0} (hb : 0 < (b:ℝ)) (hb' : (b:ℝ) ≤ 1) (ξ v : Point d) :
    error b ξ (ξ+v) ≤ factor b v * weight (momentumDirection v) ξ := by
  rw [error,weight,SharpPlane.root_sq,sq_abs,sub_add_cancel_left]
  by_cases h : 0 ≤ shellX d 0 ξ
  · rw [positiveShell,max_eq_left h,shift,heatSymbol_eq_momentumLength,
      show momentumLength (-v) = momentumLength v by simp [momentumLength],
      neg_mul]
    have he := approx hb hb' (momentumLength_nonneg v) h
      ⟪physicalMomentum ξ,momentumDirection v⟫_ℝ
    refine (mul_le_mul_of_nonneg_left he h).trans_eq ?_
    rw [factor,heatSymbol_eq_momentumLength]
    push_cast
    ring
  simp only [positiveShell,max_eq_right (le_of_not_ge h),zero_mul,zero_pow (by decide : 3 ≠ 0),
    zero_add,mul_zero,le_refl]

end TailHeat
end HighDimensionalNeumannPolya
