module

public import HighDimensionalNeumannPolya.SourceRadialTraceBounds

/-!
Marked trace identities with the original common cutoff. The cutoff
is fixed before the external mark is chosen.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem sourceRadialCommonEdges_marked_trace_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (m : BoundedSymbol (Point d)) (us : List CompactRadialProfile)
    (as : List SourceRadialLetter) (hn : 2 ≤ as.length)
    (hs : ∀ a ∈ as, a.weight ∈ us) :
    operatorTrace (m.operator volume *
      supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us as)) =
        operatorTrace (m.operator volume * sourceRadialWordOperator Ω v τ hτ as) := by
  have hne : as ≠ [] := by intro h; subst as; simp at hn
  have hclass := (sourceRadialWord_isTraceClass_of_length Ω hfinite v hτ as hn).comp_left
    (m.operator volume)
  rw [sourceRadialCommonEdges_operator Ω v hτ us as hne hs, ← mul_assoc]
  have hc := operatorTrace_cyclic hclass (((radialEndpointCutoff us).symbol v).operator volume)
  have he : ((radialEndpointCutoff us).symbol v).operator volume *
      sourceRadialWordOperator Ω v τ hτ as = sourceRadialWordOperator Ω v τ hτ as := by
    unfold sourceRadialWordOperator SourceRadialLetter.operator
    apply endpoint_mul_word _ _ _ as hne
    intro a ha
    exact radialEndpointCutoff_operator_mul us a.weight (hs a ha) v
  change operatorTrace (((radialEndpointCutoff us).symbol v).operator volume *
    (m.operator volume * sourceRadialWordOperator Ω v τ hτ as)) =
      operatorTrace ((m.operator volume * sourceRadialWordOperator Ω v τ hτ as) *
        ((radialEndpointCutoff us).symbol v).operator volume) at hc
  rw [← mul_assoc, boundedSymbol_operator_mul_comm volume _ m, mul_assoc, he] at hc
  exact hc.symm

theorem sourceRadialCommonEdges_firstWord_operator_eq (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (us : List CompactRadialProfile)
    (s : FirstWordDescriptor SourceRadialLetter) (hs : s.edge.kind = .damped) :
    supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us s.word) =
      supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us s.before) *
        radialDampedOperator Ω v s.edge.weight (radialEndpointCutoff us) τ hτ *
          supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us s.after) := by
  simp only [supportedRadialWordOperator, sourceRadialCommonEdges, FirstWordDescriptor.word,
    List.map_append, List.prod_append, List.map_cons, List.prod_cons,
    SourceRadialLetter.supported, SupportedRadialEdge.operator, hs,
    RadialKernelKind.operator, radialDampedOperator, mul_assoc]

theorem sourceRadialFreeCoefficient_of_damped_mem (Ω : Opens (Point d))
    (as : List SourceRadialLetter) (q : SourceRadialLetter)
    (hq : q ∈ as) (hk : q.kind = .damped) :
    sourceRadialFreeCoefficient Ω as = 0 := by
  obtain ⟨s, hmem, he⟩ := firstWordDescriptors_edge as q hq
  have hword := firstWordDescriptors_spec as s hmem
  rw [← hword]
  apply sourceRadialFreeCoefficient_damped
  rw [he]
  exact hk

end HighDimensionalNeumannPolya
