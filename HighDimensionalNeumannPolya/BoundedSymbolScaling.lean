module

public import HighDimensionalNeumannPolya.BoundedSymbolLinear

/-! Real scalar multiples of literal bounded multipliers. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

def boundedSymbolRealScale (c : ℝ) (m : BoundedSymbol α) : BoundedSymbol α where
  symbol x := (c : ℂ) * m.symbol x
  measurable := measurable_const.mul m.measurable
  bound := ⟨|c| * m.bound, mul_nonneg (abs_nonneg c) m.bound.coe_nonneg⟩
  norm_le x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (m.norm_le x) (abs_nonneg c)

theorem boundedSymbolRealScale_operator (μ : Measure α) (c : ℝ) (m : BoundedSymbol α) :
    (boundedSymbolRealScale c m).operator μ = (c : ℂ) • m.operator μ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(boundedSymbolRealScale c m).operator_coeFn μ f,
    m.operator_coeFn μ f, Lp.coeFn_smul (c : ℂ) (m.operator μ f)] with x hc hm hs
  change (boundedSymbolRealScale c m).operator μ f x = ((c : ℂ) • m.operator μ f) x
  rw [hc, hs]
  simp only [Pi.smul_apply, smul_eq_mul, hm, boundedSymbolRealScale, mul_assoc]

end HighDimensionalNeumannPolya
