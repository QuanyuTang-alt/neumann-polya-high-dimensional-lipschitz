module

public import HighDimensionalNeumannPolya.FiniteFrameCompactAngularMovement
public import HighDimensionalNeumannPolya.SourceRadialWords

/-!
Literal source words with compact radial and smooth angular weights.
Inserting a common radial endpoint cutoff gives the genuine compact
cyclic representative. For two or more kernels its trace agrees with
the actual source word, in the same frame.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def SmoothAngularRadialWeight.ofRadial (u : CompactRadialProfile) :
    SmoothAngularRadialWeight where
  radial := u
  angular := 1
  smooth := contDiff_const
  lipschitzConstant := 0
  lipschitz := LipschitzWith.const (1 : ℝ)

structure SourceFrameCompactLetter where
  weight : SmoothAngularRadialWeight
  kind : RadialKernelKind

def sourceFrameCompactProfiles (as : List SourceFrameCompactLetter) :
    List CompactRadialProfile :=
  as.map (fun a => a.weight.radial)

def sourceFrameCompactCutoff (as : List SourceFrameCompactLetter) : CompactRadialProfile :=
  radialEndpointCutoff (sourceFrameCompactProfiles as)

def SourceFrameCompactLetter.supported (C : CompactRadialProfile) (a : SourceFrameCompactLetter) :
    FrameCompactEdge :=
  ⟨a.kind, a.weight, SmoothAngularRadialWeight.ofRadial C⟩

def sourceFrameCompactEdges (as : List SourceFrameCompactLetter) : List FrameCompactEdge :=
  as.map (SourceFrameCompactLetter.supported (sourceFrameCompactCutoff as))

variable {d : ℕ}

theorem SmoothAngularRadialWeight.ofRadial_operator (u : CompactRadialProfile)
    (ε : ℝ≥0) (r : Point d) (v : ℝ) (U : OrthogonalFrame d) :
    ((SmoothAngularRadialWeight.ofRadial u).symbol ε r v U).operator volume =
      (u.symbol v).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (u.profile (shellX d v ξ) : ℂ) * (1 : ℂ) = _
  exact mul_one _

def SourceFrameCompactLetter.operator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : SourceFrameCompactLetter) (U : OrthogonalFrame d) : FreeL2 d →L[ℂ] FreeL2 d :=
  (a.weight.symbol ε r v U).operator volume * a.kind.operator Ω τ hτ

def sourceFrameCompactWordOperator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as : List SourceFrameCompactLetter) (U : OrthogonalFrame d) : FreeL2 d →L[ℂ] FreeL2 d :=
  (as.map (fun a => a.operator Ω v τ hτ ε r U)).prod

theorem sourceFrameCompactCutoff_mul_weight (as : List SourceFrameCompactLetter)
    (a : SourceFrameCompactLetter) (ha : a ∈ as) (ε : ℝ≥0)
    (r : Point d) (v : ℝ) (U : OrthogonalFrame d) :
    ((sourceFrameCompactCutoff as).symbol v).operator volume *
      (a.weight.symbol ε r v U).operator volume = (a.weight.symbol ε r v U).operator volume := by
  have he : ((sourceFrameCompactCutoff as).symbol (d := d) v).operator volume *
      (a.weight.radial.symbol v).operator volume = (a.weight.radial.symbol v).operator volume :=
    radialEndpointCutoff_operator_mul _ _ (List.mem_map.mpr ⟨a, ha, rfl⟩) v
  unfold SmoothAngularRadialWeight.symbol
  rw [boundedSymbolMul_operator, ← mul_assoc, he]

theorem sourceFrameCompactWord_cutoff_left (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as : List SourceFrameCompactLetter) (hne : as ≠ []) (U : OrthogonalFrame d) :
    ((sourceFrameCompactCutoff as).symbol v).operator volume *
      sourceFrameCompactWordOperator Ω v τ hτ ε r as U =
        sourceFrameCompactWordOperator Ω v τ hτ ε r as U := by
  unfold sourceFrameCompactWordOperator SourceFrameCompactLetter.operator
  exact endpoint_mul_word (fun a : SourceFrameCompactLetter =>
    (a.weight.symbol ε r v U).operator volume) (fun a => a.kind.operator Ω τ hτ) _ as hne
      (fun a ha => sourceFrameCompactCutoff_mul_weight as a ha ε r v U)

theorem sourceFrameCompactEdges_operator (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as : List SourceFrameCompactLetter) (hne : as ≠ []) (U : OrthogonalFrame d) :
    frameCompactWordOperator Ω v τ hτ ε r (sourceFrameCompactEdges as) U =
      sourceFrameCompactWordOperator Ω v τ hτ ε r as U *
        ((sourceFrameCompactCutoff as).symbol v).operator volume := by
  unfold frameCompactWordOperator sourceFrameCompactEdges
  simp only [List.map_map, Function.comp_def, SourceFrameCompactLetter.supported,
    FrameCompactEdge.operator, SmoothAngularRadialWeight.ofRadial_operator]
  exact compact_word_eq_endpoint (fun a =>
    (a.weight.symbol ε r v U).operator volume) (fun a => a.kind.operator Ω τ hτ) _ as hne
      (fun a ha => sourceFrameCompactCutoff_mul_weight as a ha ε r v U)

theorem sourceFrameCompactEdges_eq_compact_cyclic (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as : List SourceFrameCompactLetter) (hne : as ≠ []) (U : OrthogonalFrame d) :
    frameCompactWordOperator Ω v τ hτ ε r (sourceFrameCompactEdges as) U =
      ((sourceFrameCompactCutoff as).symbol v).operator volume *
        sourceFrameCompactWordOperator Ω v τ hτ ε r as U *
          ((sourceFrameCompactCutoff as).symbol v).operator volume := by
  rw [sourceFrameCompactWord_cutoff_left Ω v hτ ε r as hne U,
    sourceFrameCompactEdges_operator Ω v hτ ε r as hne U]

theorem sourceFrameCompactEdges_enclosed (as : List SourceFrameCompactLetter) {v t : ℝ}
    (hs : ∀ a ∈ as, v + a.weight.radial.radius ≤ t)
    (hC : v + (sourceFrameCompactCutoff as).radius ≤ t) :
    ∀ s ∈ sourceFrameCompactEdges as, s.Enclosed v t := by
  intro s hsm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hsm
  exact ⟨hs a ha, hC⟩

theorem frameCompactWord_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (as : List FrameCompactEdge)
    (hne : as ≠ []) {v t : ℝ} (hs : ∀ s ∈ as, s.Enclosed v t)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d) (U : OrthogonalFrame d) :
    IsTraceClass (frameCompactWordOperator Ω v τ hτ ε r as U) := by
  cases as with
  | nil => exact (hne rfl).elim
  | cons s as =>
    exact (s.isTraceClass Ω hfinite (hs s List.mem_cons_self) hτ ε r U).comp_right
      (frameCompactWordOperator Ω v τ hτ ε r as U)

theorem sourceFrameCompactWord_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a b : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter) {v t : ℝ}
    (ha : v + a.weight.radial.radius ≤ t) (hb : v + b.weight.radial.radius ≤ t)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d) (U : OrthogonalFrame d) :
    IsTraceClass (sourceFrameCompactWordOperator Ω v τ hτ ε r (a :: b :: as) U) := by
  let s : FrameCompactEdge := ⟨a.kind, a.weight, b.weight⟩
  have hs : s.Enclosed v t := ⟨ha, hb⟩
  have hclass := ((s.isTraceClass Ω hfinite hs hτ ε r U).comp_right
    (b.kind.operator Ω τ hτ)).comp_right (sourceFrameCompactWordOperator Ω v τ hτ ε r as U)
  simp only [← ContinuousLinearMap.mul_def] at hclass
  convert hclass using 1
  simp only [sourceFrameCompactWordOperator, List.map_cons, List.prod_cons,
    SourceFrameCompactLetter.operator, FrameCompactEdge.operator, s, mul_assoc]

theorem sourceFrameCompactEdges_trace_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a b : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter) {v t : ℝ}
    (ha : v + a.weight.radial.radius ≤ t) (hb : v + b.weight.radial.radius ≤ t)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d) (U : OrthogonalFrame d) :
    operatorTrace (frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCompactEdges (a :: b :: as)) U) =
        operatorTrace (sourceFrameCompactWordOperator Ω v τ hτ ε r (a :: b :: as) U) := by
  have hclass := sourceFrameCompactWord_isTraceClass Ω hfinite a b as ha hb hτ ε r U
  rw [sourceFrameCompactEdges_operator Ω v hτ ε r _ (List.cons_ne_nil _ _) U]
  have hc := operatorTrace_cyclic hclass
    (((sourceFrameCompactCutoff (a :: b :: as)).symbol v).operator volume)
  change operatorTrace (((sourceFrameCompactCutoff (a :: b :: as)).symbol v).operator volume *
    sourceFrameCompactWordOperator Ω v τ hτ ε r (a :: b :: as) U) = _ at hc
  rw [sourceFrameCompactWord_cutoff_left Ω v hτ ε r _ (List.cons_ne_nil _ _) U] at hc
  exact hc.symm

end HighDimensionalNeumannPolya
