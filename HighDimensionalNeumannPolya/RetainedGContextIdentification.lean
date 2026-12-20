module

public import HighDimensionalNeumannPolya.ScalarCoefficientContexts
public import HighDimensionalNeumannPolya.RetainedGFiniteMarkedWords
public import HighDimensionalNeumannPolya.OriginalPolynomialWordIdentification

/-!
Every original angular replacement context is exactly one marked closed
word. The suffix has angular power one and the prefix has angular power
zero. A compact trace-class anchor justifies rotation to the marked
vertex; no individual unanchored factor is assumed trace class.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def RetainedRadialCoefficient.gLetter (s : RetainedRadialCoefficient) (p : ℕ) :
    RetainedGKernelLetter := (⟨⟨s.powers, p⟩, s.positiveCutoff⟩, s.kind)

def retainedGContextMarkedWord
    (c : List RetainedRadialCoefficient × RetainedRadialCoefficient ×
      List RetainedRadialCoefficient) : RetainedGMarkedClosedWord :=
  ⟨⟨c.2.1.powers, 0⟩, c.2.1.kind,
    c.2.2.map (fun s => s.gLetter 1) ++ c.1.map (fun s => s.gLetter 0)⟩

theorem retainedGContextMarkedWord_remaining_ne
    (c : List RetainedRadialCoefficient × RetainedRadialCoefficient ×
      List RetainedRadialCoefficient) (hn : 2 ≤ (c.1 ++ c.2.1 :: c.2.2).length) :
    (retainedGContextMarkedWord c).remaining ≠ [] := by
  intro h
  have hz := congrArg List.length h
  simp only [retainedGContextMarkedWord, List.length_append, List.length_map,
    List.length_nil] at hz
  simp only [List.length_append, List.length_cons] at hn
  omega

variable {d : ℕ}

theorem retainedGContextRelativeTrace_eq_marked (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (c : List RetainedRadialCoefficient × RetainedRadialCoefficient ×
      List RetainedRadialCoefficient) (hn : 2 ≤ (c.1 ++ c.2.1 :: c.2.2).length) :
    scalarCoefficientContextRelativeTrace Ω τ hτ c
      (fun s => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, 0⟩ s.positiveCutoff)
      (fun s => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, 1⟩ s.positiveCutoff)
      RetainedRadialCoefficient.kind =
      retainedGMarkedClosedRelativeTrace Ω ε ha hδ hδt hl hR r hr
        G (2 * G) (retainedGContextMarkedWord c).marked
        (retainedGContextMarkedWord c).kind τ hτ (retainedGContextMarkedWord c).remaining := by
  let u := fun s : RetainedRadialCoefficient =>
    retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, 0⟩ s.positiveCutoff
  let v := fun s : RetainedRadialCoefficient =>
    retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, 1⟩ s.positiveCutoff
  let m := retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G (2 * G) ⟨c.2.1.powers, 0⟩
  let E := (physicalSupportAnchorSymbol (d := d) ε t).operator volume
  let C := physicalSupportEndpoint ε t d
  let before := c.1.map (fun s => (u s, s.kind))
  let after := (boundedSymbolSub (u c.2.1) (v c.2.1), c.2.1.kind) ::
    c.2.2.map (fun s => (v s, s.kind))
  have hm : ∀ ξ, (boundedSymbolSub (u c.2.1) (v c.2.1)).symbol ξ = m.symbol ξ :=
    retainedGPowerSymbol_angular_removed ε ha hδ hδt hl hR r hr G _ c.2.1.positiveCutoff
  have hmo : (boundedSymbolSub (u c.2.1) (v c.2.1)).operator volume = m.operator volume :=
    BoundedSymbol.operator_eq_of_symbol_eq _ volume _ hm
  have hCu (s : RetainedRadialCoefficient) (p : ℕ) (ξ : Point d) :
      (C.symbol 0).symbol ξ *
        (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, p⟩ s.positiveCutoff).symbol ξ =
        (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, p⟩ s.positiveCutoff).symbol ξ :=
    physicalSupportEndpoint_mul_supported ε
      (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G ⟨s.powers, p⟩)
      (physicalRetainedGPower_supported ε ha t l r R G ⟨s.powers, p⟩) _ (fun _ => rfl) ξ
  have hC : ∀ x ∈ before ++ after, ∀ ξ, (C.symbol 0).symbol ξ * x.1.symbol ξ = x.1.symbol ξ := by
    intro x hx ξ
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      exact hCu s 0 ξ
    · rcases List.mem_cons.mp hx with rfl | hx
      · change _ * ((u c.2.1).symbol ξ - (v c.2.1).symbol ξ) = _
        rw [mul_sub, hCu c.2.1 0 ξ, hCu c.2.1 1 ξ]
        rfl
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
        exact hCu s 1 ξ
  have hEu (s : RetainedRadialCoefficient) (p : ℕ) :
      E * (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, p⟩ s.positiveCutoff).operator
        volume =
        (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, p⟩ s.positiveCutoff).operator
          volume :=
    physicalSupportAnchorSymbol_mul_retained ε ha hδ hδt hl hR r hr G ⟨⟨s.powers, p⟩, s.positiveCutoff⟩
  have hE : ∀ x ∈ before ++ after, E * x.1.operator volume = x.1.operator volume := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      exact hEu s 0
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [hmo]
        exact physicalSupportAnchorSymbol_mul_marked ε ha (hδ.trans_le hδt) hl r hr R G (2 * G) _
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
        exact hEu s 1
  have hna : after ≠ [] := List.cons_ne_nil _ _
  have hnb : 2 ≤ (before ++ after).length := by
    simpa only [before, after, List.length_append, List.length_cons, List.length_map] using hn
  have hnr : 2 ≤ (after ++ before).length := by
    simp only [List.length_append] at hnb ⊢
    omega
  have hCr : ∀ x ∈ after ++ before, ∀ ξ, (C.symbol 0).symbol ξ * x.1.symbol ξ = x.1.symbol ξ := by
    intro x hx
    apply hC x
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_right _ hx
    · exact List.mem_append_left _ hx
  have hta : ∀ x ∈ after, IsTraceClass (x.1.operator volume * x.2.operator Ω τ hτ * E) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hmo]
      exact physicalSupportedKernelAnchor_isTraceClass Ω hfinite ε
        (contDiff_physicalHighGCutoff (2 * G)
          (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G ⟨c.2.1.powers, 0⟩))
        ((physicalRetainedGPower_supported ε ha t l r R G ⟨c.2.1.powers, 0⟩).highGCutoff (2 * G))
        m (fun _ => rfl) τ hτ c.2.1.kind
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      exact physicalSupportedKernelAnchor_isTraceClass Ω hfinite ε
        (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G ⟨s.powers, 1⟩)
        (physicalRetainedGPower_supported ε ha t l r R G ⟨s.powers, 1⟩)
        (v s) (fun _ => rfl) τ hτ s.kind
  have hrot := scalarSourceWordOperator_trace_rotate_supported Ω τ hτ E before after hna
    Prod.fst Prod.snd hE
    (scalarSourceWordOperator_isTraceClass Ω hfinite 0 τ hτ C _ hnb _ _ hC)
    (scalarSourceWordOperator_isTraceClass Ω hfinite 0 τ hτ C _ hnr _ _ hCr) hta
  have hclosed := (retainedGMarkedClosedWord_trace_eq Ω hfinite ε ha hδ hδt hl hR r hr
    G (2 * G) (retainedGContextMarkedWord c).marked (retainedGContextMarkedWord c).kind τ hτ
    _ (retainedGContextMarkedWord_remaining_ne c hn)).2
  have htrace :
      operatorTrace (scalarSourceWordOperator Ω τ hτ (scalarCoefficientContextWord c u v
        RetainedRadialCoefficient.kind) Prod.fst Prod.snd) =
        operatorTrace (retainedGMarkedClosedWordOperator Ω ε ha hδ hδt hl hR r hr G (2 * G)
          (retainedGContextMarkedWord c).marked (retainedGContextMarkedWord c).kind τ hτ
          (retainedGContextMarkedWord c).remaining) := by
    change operatorTrace (scalarSourceWordOperator Ω τ hτ (before ++ after) Prod.fst Prod.snd) = _
    rw [hrot, hclosed]
    simp only [after, before, scalarSourceWordOperator, List.map_append, List.map_cons,
      List.map_map, Function.comp_def, List.prod_append, List.prod_cons, hmo,
      retainedGContextMarkedWord, RetainedRadialCoefficient.gLetter, u, v, m, mul_assoc]
  have hcoeff :
      ((scalarCoefficientContextWord c u v RetainedRadialCoefficient.kind).map
        (fun x => x.2.freeScalar)).prod =
      (retainedGContextMarkedWord c).kind.freeScalar *
        retainedGKernelFreeScalar (retainedGContextMarkedWord c).remaining := by
    simp only [scalarCoefficientContextWord, List.map_append, List.map_cons,
      List.map_map, Function.comp_def, List.prod_append, List.prod_cons,
      retainedGContextMarkedWord, RetainedRadialCoefficient.gLetter, retainedGKernelFreeScalar]
    ring
  have hvalue (ξ : Point d) :
      scalarSourceFreeValue (scalarCoefficientContextWord c u v RetainedRadialCoefficient.kind)
        Prod.fst ξ =
      m.symbol ξ * scalarSourceFreeValue (retainedGContextMarkedWord c).remaining
        (fun x => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G x.1.powers x.1.positiveCutoff) ξ := by
    simp only [scalarSourceFreeValue, scalarCoefficientContextWord, List.map_append,
      List.map_cons, List.map_map, Function.comp_def, List.prod_append, List.prod_cons,
      retainedGContextMarkedWord, RetainedRadialCoefficient.gLetter, u, v]
    rw [hm]
    ring
  change scalarCoefficientContextRelativeTrace Ω τ hτ c u v RetainedRadialCoefficient.kind = _
  unfold scalarCoefficientContextRelativeTrace scalarSourceRelativeTrace
    retainedGMarkedClosedRelativeTrace
  rw [htrace, hcoeff]
  simp_rw [hvalue]
  rfl

end HighDimensionalNeumannPolya
