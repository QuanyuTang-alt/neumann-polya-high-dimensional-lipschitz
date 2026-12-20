module

public import HighDimensionalNeumannPolya.CompactMultiplierHom

/-!
The continuous functional calculus of an actual bounded measurable
multiplier is pointwise composition. A compact disk representation
avoids any false assertion about pointwise versus essential spectra.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
theorem continuousMap_cfc_apply (f : ℂ → ℂ) (hf : Continuous f)
    (a : C(X, ℂ)) (x : X) :
    cfc f a x = f (a x) := by
  have he := (ContinuousMap.evalStarAlgHom ℂ ℂ x).map_cfc f a
    hf.continuousOn (continuous_eval_const x)
    (by infer_instance) (by infer_instance)
  change cfc f a x = cfc f (a x) at he
  exact he.trans (cfc_algebraMap (a x) f)

theorem compactMultiplierHom_cfc_coeFn (r : Point d → X) (hr : Measurable r)
    (a : C(X, ℂ)) (f : ℂ → ℂ) (hf : Continuous f) (u : FreeL2 d) :
    cfc f (compactMultiplierHom r hr a) u =ᵐ[volume]
      fun ξ => f (a (r ξ)) * u ξ := by
  have ha : IsStarNormal a := by infer_instance
  have hφa : IsStarNormal (compactMultiplierHom r hr a) :=
    ha.map (compactMultiplierHom r hr)
  rw [← (compactMultiplierHom r hr).map_cfc f a hf.continuousOn
    (compactMultiplierHom_continuous r hr) ha hφa]
  change (compactMultiplierSymbol r hr (cfc f a)).operator volume u =ᵐ[volume] _
  apply ((compactMultiplierSymbol r hr (cfc f a)).operator_coeFn volume u).trans
  exact Filter.Eventually.of_forall fun ξ => by
    change cfc f a (r ξ) * u ξ = _
    rw [continuousMap_cfc_apply f hf]

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem BoundedSymbol.cfc_coeFn (m : BoundedSymbol (Point d))
    (f : ℂ → ℂ) (hf : Continuous f) (u : FreeL2 d) :
    cfc f (m.operator volume) u =ᵐ[volume] fun ξ => f (m.symbol ξ) * u ξ := by
  let S : Set ℂ := Metric.closedBall 0 (m.bound : ℝ)
  let : CompactSpace S := isCompact_iff_compactSpace.mp
    (isCompact_closedBall (0 : ℂ) (m.bound : ℝ))
  let r : Point d → S := fun ξ => ⟨m.symbol ξ, by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using m.norm_le ξ⟩
  have hr : Measurable r := m.measurable.subtype_mk
  let a : C(S, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have he : compactMultiplierHom r hr a = m.operator volume := by
    change (compactMultiplierSymbol r hr a).operator volume = m.operator volume
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    rfl
  rw [← he]
  exact compactMultiplierHom_cfc_coeFn r hr a f hf u

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem BoundedSymbol.cfc_eq_of_symbol_eq (m n : BoundedSymbol (Point d))
    (f : ℂ → ℂ) (hf : Continuous f) (h : ∀ ξ, n.symbol ξ = f (m.symbol ξ)) :
    cfc f (m.operator volume) = n.operator volume := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [m.cfc_coeFn f hf u, n.operator_coeFn volume u] with ξ hm hn
  rw [hm, hn, h ξ]

end HighDimensionalNeumannPolya
