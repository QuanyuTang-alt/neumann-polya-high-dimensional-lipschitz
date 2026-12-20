module

public import HighDimensionalNeumannPolya.BoundedSymbolProducts

/-! Literal sums and differences of bounded measurable L² multipliers. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

def boundedSymbolAdd (u v : BoundedSymbol α) : BoundedSymbol α where
  symbol x := u.symbol x + v.symbol x
  measurable := u.measurable.add v.measurable
  bound := u.bound + v.bound
  norm_le x := (norm_add_le _ _).trans (add_le_add (u.norm_le x) (v.norm_le x))

def boundedSymbolSub (u v : BoundedSymbol α) : BoundedSymbol α where
  symbol x := u.symbol x - v.symbol x
  measurable := u.measurable.sub v.measurable
  bound := u.bound + v.bound
  norm_le x := (norm_sub_le _ _).trans (add_le_add (u.norm_le x) (v.norm_le x))

theorem boundedSymbolAdd_operator (μ : Measure α) (u v : BoundedSymbol α) :
    (boundedSymbolAdd u v).operator μ = u.operator μ + v.operator μ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(boundedSymbolAdd u v).operator_coeFn μ f,
    u.operator_coeFn μ f, v.operator_coeFn μ f,
    Lp.coeFn_add (u.operator μ f) (v.operator μ f)] with x ha hu hv hs
  change (boundedSymbolAdd u v).operator μ f x = (u.operator μ f + v.operator μ f) x
  rw [ha, hs]
  simp only [Pi.add_apply]
  rw [hu, hv]
  exact add_mul _ _ _

theorem boundedSymbolSub_operator (μ : Measure α) (u v : BoundedSymbol α) :
    (boundedSymbolSub u v).operator μ = u.operator μ - v.operator μ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(boundedSymbolSub u v).operator_coeFn μ f,
    u.operator_coeFn μ f, v.operator_coeFn μ f,
    Lp.coeFn_sub (u.operator μ f) (v.operator μ f)] with x ha hu hv hs
  change (boundedSymbolSub u v).operator μ f x = (u.operator μ f - v.operator μ f) x
  rw [ha, hs]
  simp only [Pi.sub_apply]
  rw [hu, hv]
  exact sub_mul _ _ _

end HighDimensionalNeumannPolya
