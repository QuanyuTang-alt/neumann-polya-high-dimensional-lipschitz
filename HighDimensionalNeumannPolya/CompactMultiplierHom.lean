module

public import HighDimensionalNeumannPolya.ShellTestMultiplier
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Star

/-!
A continuous star algebra representation by genuine L² multipliers.
The source compact space need only be reached by a measurable map.
This supplies the functional-calculus identification without assuming
that every pointwise multiplier value belongs to its essential spectrum.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

def compactMultiplierSymbol (r : Point d → X) (hr : Measurable r) (f : C(X, ℂ)) :
    BoundedSymbol (Point d) where
  symbol := fun ξ => f (r ξ)
  measurable := f.continuous.measurable.comp hr
  bound := ‖f‖₊
  norm_le _ξ := f.norm_coe_le_norm _

def compactMultiplierHom (r : Point d → X) (hr : Measurable r) :
    C(X, ℂ) →⋆ₐ[ℂ] (FreeL2 d →L[ℂ] FreeL2 d) where
  toFun f := (compactMultiplierSymbol r hr f).operator volume
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro u
    change (compactMultiplierSymbol r hr 0).operator volume u = 0
    apply Lp.ext
    filter_upwards [(compactMultiplierSymbol r hr 0).operator_coeFn volume u,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Point d))] with ξ hξ hz
    rw [hz, hξ]
    simp only [compactMultiplierSymbol, ContinuousMap.zero_apply, zero_mul, Pi.zero_apply]
  map_one' := by
    apply ContinuousLinearMap.ext
    intro u
    change (compactMultiplierSymbol r hr 1).operator volume u = u
    apply Lp.ext
    filter_upwards [(compactMultiplierSymbol r hr 1).operator_coeFn volume u]
      with ξ hξ
    simpa only [compactMultiplierSymbol, ContinuousMap.one_apply, one_mul] using hξ
  map_add' f g := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [(compactMultiplierSymbol r hr (f + g)).operator_coeFn volume u,
      (compactMultiplierSymbol r hr f).operator_coeFn volume u,
      (compactMultiplierSymbol r hr g).operator_coeFn volume u,
      Lp.coeFn_add ((compactMultiplierSymbol r hr f).operator volume u)
        ((compactMultiplierSymbol r hr g).operator volume u)] with ξ hfg hf hg ha
    change (compactMultiplierSymbol r hr (f + g)).operator volume u ξ =
      ((compactMultiplierSymbol r hr f).operator volume u +
        (compactMultiplierSymbol r hr g).operator volume u) ξ
    rw [ha]
    change (compactMultiplierSymbol r hr (f + g)).operator volume u ξ =
      (compactMultiplierSymbol r hr f).operator volume u ξ +
        (compactMultiplierSymbol r hr g).operator volume u ξ
    rw [hfg, hf, hg]
    simp only [compactMultiplierSymbol, ContinuousMap.add_apply, add_mul]
  map_mul' f g := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [(compactMultiplierSymbol r hr (f * g)).operator_coeFn volume u,
      (compactMultiplierSymbol r hr f).operator_coeFn volume
        ((compactMultiplierSymbol r hr g).operator volume u),
      (compactMultiplierSymbol r hr g).operator_coeFn volume u] with ξ hfg hf hg
    change (compactMultiplierSymbol r hr (f * g)).operator volume u ξ =
      (compactMultiplierSymbol r hr f).operator volume
        ((compactMultiplierSymbol r hr g).operator volume u) ξ
    rw [hfg, hf, hg]
    simp only [compactMultiplierSymbol, ContinuousMap.mul_apply, mul_assoc]
  commutes' z := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [(compactMultiplierSymbol r hr (algebraMap ℂ C(X, ℂ) z)).operator_coeFn
      volume u, Lp.coeFn_smul z u] with ξ hm hs
    change (compactMultiplierSymbol r hr (algebraMap ℂ C(X, ℂ) z)).operator volume u ξ =
      (z • u) ξ
    rw [hm, hs]
    rfl
  map_star' f := by
    change (compactMultiplierSymbol r hr (star f)).operator volume =
      ((compactMultiplierSymbol r hr f).operator volume).adjoint
    rw [BoundedSymbol.adjoint_operator]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    rfl

theorem compactMultiplierHom_norm_le (r : Point d → X) (hr : Measurable r) (f : C(X, ℂ)) :
    ‖compactMultiplierHom r hr f‖ ≤ ‖f‖ := by
  change ‖(compactMultiplierSymbol r hr f).operator volume‖ ≤ ‖f‖
  exact (compactMultiplierSymbol r hr f).norm_operator_le volume

theorem compactMultiplierHom_continuous (r : Point d → X) (hr : Measurable r) :
    Continuous (compactMultiplierHom r hr) := by
  let L := (compactMultiplierHom r hr).toLinearMap.mkContinuous 1 (fun f => by
    change ‖compactMultiplierHom r hr f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using compactMultiplierHom_norm_le r hr f)
  exact L.continuous

end HighDimensionalNeumannPolya
