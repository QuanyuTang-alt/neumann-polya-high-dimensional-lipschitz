module

public import HighDimensionalNeumannPolya.SmallMultiplierCompactMixedTrace

/-!
Every literal finite source relative trace with at least two kernels.
The common cutoff is the original one and is chosen before the small
error. No radial restriction is imposed on that error.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 800000 in
theorem smallMultiplier_sourceFrameTrace_constant (ε : ℝ≥0) (T : ℝ)
    (C τ : ℝ≥0) (hτ : 0 < τ) (a b : SourceFrameCompactLetter)
    (as : List SourceFrameCompactLetter) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ, ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → 4 ≤ d →
      ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      ∀ η : ℝ, 0 < η → ∀ m : BoundedSymbol (Point d),
      (∀ ξ, ‖m.symbol ξ‖ ≤ η) →
      IsHilbertSchmidt (positionCommutator Ω m) →
      hilbertSchmidtNorm (positionCommutator Ω m) ≤
        η * C * Real.sqrt (relativeHeatMass Ω hfinite) →
      ∀ v t : ℝ, (∀ x ∈ a :: b :: as, v + x.weight.radial.radius ≤ t) →
      v + (sourceFrameCompactCutoff (a :: b :: as)).radius ≤ t →
      0 ≤ t → t ≤ T → 2 * |t| ≤ (d : ℝ) / 2 → ∀ U : OrthogonalFrame d,
      ‖sourceFrameMarkedRelativeTrace Ω v τ hτ ε r m (a :: b :: as) U‖ ≤
        η * K * relativeHeatMass Ω hfinite := by
  classical
  by_cases hmixed : ∃ q ∈ a :: b :: as, q.kind = .damped
  · obtain ⟨q, hqmem, hq⟩ := hmixed
    obtain ⟨before, after, hword⟩ := List.mem_iff_append.mp hqmem
    let cutoff := sourceFrameCompactCutoff (a :: b :: as)
    let s := q.supported cutoff
    let bs := sourceFrameCommonEdges cutoff after
    let cs := sourceFrameCommonEdges cutoff before
    have hne : bs ++ cs ≠ [] := by
      intro hn
      have hl := congrArg List.length hn
      have hlen : 2 ≤ (before ++ q :: after).length := by
        rw [← hword]
        simp only [List.length_cons]
        omega
      simp only [bs, cs, sourceFrameCommonEdges, List.length_append, List.length_map,
        List.length_nil] at hl
      simp only [List.length_append, List.length_cons] at hlen
      omega
    have hsKind : s.kind = .damped := hq
    obtain ⟨K, hK, hbound⟩ := smallMultiplier_compactDampedComplement_trace_constant
      ε T C τ hτ s hsKind bs cs hne
    refine ⟨K, hK, ?_⟩
    intro d Ω hfinite hpos hd r hr η hη m hm hmc hcnm v t hprofiles hcut ht htT hp U
    have hs : s.Enclosed v t := ⟨hprofiles q hqmem, hcut⟩
    have he : sourceFrameCompactEdges (a :: b :: as) = cs ++ s :: bs := by
      change sourceFrameCommonEdges cutoff (a :: b :: as) = _
      rw [hword, sourceFrameCommonEdges_append]
      rfl
    have hwhole : ∀ x ∈ cs ++ s :: bs, x.Enclosed v t := by
      rw [← he]
      exact sourceFrameCompactEdges_enclosed _ hprofiles hcut
    have hpaths : ∀ x ∈ bs ++ cs, x.Enclosed v t := by
      intro x hx
      apply hwhole x
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_right _ (List.mem_cons_of_mem s hx)
      · exact List.mem_append_left _ hx
    have h := hbound d Ω hfinite hpos hd r hr η hη m hm hmc hcnm v t hs hpaths ht htT hp U
    have hS := s.isTraceClass Ω hfinite hs hτ ε r U
    have heTrace : operatorTrace (m.operator volume *
        frameCompactWordOperator Ω v τ hτ ε r (sourceFrameCompactEdges (a :: b :: as)) U) =
      operatorTrace (s.operator Ω v τ hτ ε r U *
        (frameCompactWordOperator Ω v τ hτ ε r bs U * m.operator volume *
          frameCompactWordOperator Ω v τ hτ ε r cs U)) := by
      rw [he, frameCompactWordOperator_append]
      change operatorTrace (m.operator volume *
        (frameCompactWordOperator Ω v τ hτ ε r cs U *
          (s.operator Ω v τ hτ ε r U * frameCompactWordOperator Ω v τ hτ ε r bs U))) = _
      have hc := operatorTrace_cyclic
        (hS.comp_right (frameCompactWordOperator Ω v τ hτ ε r bs U))
        (m.operator volume * frameCompactWordOperator Ω v τ hτ ε r cs U)
      simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hc
    have hfree : sourceRadialFreeCoefficient Ω (sourceFrameRadialLetters (a :: b :: as)) = 0 :=
      sourceRadialFreeCoefficient_of_damped_mem Ω _ q.radialLetter
        (List.mem_map.mpr ⟨q, hqmem, rfl⟩) hq
    unfold sourceFrameMarkedRelativeTrace
    rw [hfree, zero_mul, sub_zero,
      ← sourceFrameCompactEdges_marked_trace_eq Ω hfinite a b as v hτ ε r m U, heTrace]
    exact h.2
  · have hk : ∀ x ∈ a :: b :: as, x.kind = .position := by
      intro x hx
      cases h : x.kind with
      | position => rfl
      | damped => exact (hmixed ⟨x, hx, h⟩).elim
    refine ⟨smallFrameSourceProjectionConstant ε T C a (b :: as),
      smallFrameSourceProjectionConstant_nonneg ε C.coe_nonneg a (b :: as), ?_⟩
    intro d Ω hfinite hpos hd r hr η hη m hm hmc hcnm v t hprofiles _ ht htT hp U
    exact smallMultiplier_sourceFrameProjectionTrace_le Ω hfinite hpos hd ε r hr hη.le C.coe_nonneg
      m (m.norm_operator_le_of_small_symbol hη hm) hmc hcnm a b as hk hprofiles ht htT hp hτ U

end HighDimensionalNeumannPolya
