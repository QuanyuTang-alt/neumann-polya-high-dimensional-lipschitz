module

public import HighDimensionalNeumannPolya.BoundedSymbolLinear

/-! Exact finite sums of genuine bounded measurable multipliers. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal BigOperators

namespace HighDimensionalNeumannPolya

variable {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]

def finiteBoundedSymbol (s : Finset ι) (m : ι → BoundedSymbol α) : BoundedSymbol α where
  symbol x := ∑ i ∈ s, (m i).symbol x
  measurable := Finset.measurable_sum s (fun i _ => (m i).measurable)
  bound := ∑ i ∈ s, (m i).bound
  norm_le x := (norm_sum_le _ _).trans (by
    simp only [NNReal.coe_sum]
    exact Finset.sum_le_sum (fun i _ => (m i).norm_le x))

theorem finiteBoundedSymbol_operator (μ : Measure α) (s : Finset ι)
    (m : ι → BoundedSymbol α) :
    (finiteBoundedSymbol s m).operator μ = ∑ i ∈ s, (m i).operator μ := by
  induction s using Finset.induction_on with
  | empty =>
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [(finiteBoundedSymbol ∅ m).operator_coeFn μ f,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with x hx hz
    change (finiteBoundedSymbol ∅ m).operator μ f x = (0 : Lp ℂ 2 μ) x
    rw [hx, hz]
    simp only [finiteBoundedSymbol, Finset.sum_empty, zero_mul, Pi.zero_apply]
  | @insert i s hi ih =>
    have he : (finiteBoundedSymbol (insert i s) m).operator μ =
        (boundedSymbolAdd (m i) (finiteBoundedSymbol s m)).operator μ := by
      apply BoundedSymbol.operator_eq_of_symbol_eq
      intro x
      simp only [finiteBoundedSymbol, boundedSymbolAdd, Finset.sum_insert hi]
    rw [he, boundedSymbolAdd_operator, ih, Finset.sum_insert hi]

end HighDimensionalNeumannPolya
