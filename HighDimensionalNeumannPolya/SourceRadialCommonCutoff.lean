module

public import HighDimensionalNeumannPolya.SourceRadialWords

/-!
Compact representatives with a prescribed common cutoff. The same
cutoff can enclose original, derivative, and argument profiles.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def sourceRadialCommonEdges (us : List CompactRadialProfile)
    (as : List SourceRadialLetter) : List SupportedRadialEdge :=
  as.map (SourceRadialLetter.supported (radialEndpointCutoff us))

variable {d : ℕ}

theorem sourceRadialCommonEdges_operator (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (us : List CompactRadialProfile)
    (as : List SourceRadialLetter) (hne : as ≠ [])
    (hs : ∀ a ∈ as, a.weight ∈ us) :
    supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us as) =
      sourceRadialWordOperator Ω v τ hτ as *
        ((radialEndpointCutoff us).symbol v).operator volume := by
  unfold supportedRadialWordOperator sourceRadialCommonEdges
  simp only [List.map_map, Function.comp_def, SourceRadialLetter.supported,
    SupportedRadialEdge.operator]
  exact compact_word_eq_endpoint (fun a => (a.weight.symbol v).operator volume)
    (fun a => a.kind.operator Ω τ hτ) _ as hne
      (fun a ha => radialEndpointCutoff_operator_mul us a.weight (hs a ha) v)

theorem sourceRadialCommonEdges_enclosed (us : List CompactRadialProfile)
    (as : List SourceRadialLetter) {v t : ℝ}
    (hs : ∀ a ∈ as, a.weight ∈ us)
    (hu : ∀ u ∈ us, v + u.radius ≤ t)
    (hC : v + (radialEndpointCutoff us).radius ≤ t) :
    ∀ s ∈ sourceRadialCommonEdges us as, s.Enclosed v t := by
  intro s hs'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs'
  exact ⟨hu a.weight (hs a ha), hC⟩

end HighDimensionalNeumannPolya
