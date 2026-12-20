module

public import HighDimensionalNeumannPolya.RadialEndpointCutoff

/-!
Literal source words u₁ K₁ ... uₙ Kₙ and their compact cyclic
representatives. A single-kernel source trace uses the compact
representative; words with at least two kernels are themselves trace
class, and their genuine traces agree with the representative.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

section Algebra

variable {A β : Type*} [Monoid A]

theorem endpoint_mul_word (m k : β → A) (C : A) (as : List β)
    (hne : as ≠ []) (hC : ∀ a ∈ as, C * m a = m a) :
    C * (as.map (fun a => m a * k a)).prod =
      (as.map (fun a => m a * k a)).prod := by
  cases as with
  | nil => exact (hne rfl).elim
  | cons a as =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [hC a (by simp)]

theorem compact_word_eq_endpoint (m k : β → A) (C : A) (as : List β)
    (hne : as ≠ []) (hC : ∀ a ∈ as, C * m a = m a) :
    (as.map (fun a => m a * k a * C)).prod =
      (as.map (fun a => m a * k a)).prod * C := by
  induction as with
  | nil => exact (hne rfl).elim
  | cons a as ih =>
    cases as with
    | nil => simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    | cons b bs =>
      have hs : ∀ q ∈ b :: bs, C * m q = m q := by
        intro q hq
        exact hC q (List.mem_cons_of_mem a hq)
      rw [List.map_cons, List.prod_cons,
        ih (List.cons_ne_nil _ _) hs]
      rw [mul_assoc, ← mul_assoc C, endpoint_mul_word m k C (b :: bs)
        (List.cons_ne_nil _ _) hs]
      simp only [List.map_cons, List.prod_cons, mul_assoc]

end Algebra

structure SourceRadialLetter where
  weight : CompactRadialProfile
  kind : RadialKernelKind

def SourceRadialLetter.supported (C : CompactRadialProfile) (a : SourceRadialLetter) :
    SupportedRadialEdge := ⟨a.kind, a.weight, C⟩

def sourceRadialProfiles (as : List SourceRadialLetter) : List CompactRadialProfile :=
  as.map SourceRadialLetter.weight

def sourceRadialCutoff (as : List SourceRadialLetter) : CompactRadialProfile :=
  radialEndpointCutoff (sourceRadialProfiles as)

def sourceRadialEdges (as : List SourceRadialLetter) : List SupportedRadialEdge :=
  as.map (SourceRadialLetter.supported (sourceRadialCutoff as))

variable {d : ℕ}

def SourceRadialLetter.operator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a : SourceRadialLetter) : FreeL2 d →L[ℂ] FreeL2 d :=
  (a.weight.symbol v).operator volume * a.kind.operator Ω τ hτ

def sourceRadialWordOperator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (as : List SourceRadialLetter) : FreeL2 d →L[ℂ] FreeL2 d :=
  (as.map (SourceRadialLetter.operator Ω v τ hτ)).prod

theorem sourceRadialCutoff_mul_weight (as : List SourceRadialLetter)
    (a : SourceRadialLetter) (ha : a ∈ as) (v : ℝ) :
    ((sourceRadialCutoff as).symbol (d := d) v).operator volume *
      (a.weight.symbol v).operator volume = (a.weight.symbol v).operator volume :=
  radialEndpointCutoff_operator_mul _ _ (List.mem_map.mpr ⟨a, ha, rfl⟩) v

theorem sourceRadialWord_cutoff_left (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (as : List SourceRadialLetter) (hne : as ≠ []) :
    ((sourceRadialCutoff as).symbol v).operator volume *
      sourceRadialWordOperator Ω v τ hτ as = sourceRadialWordOperator Ω v τ hτ as := by
  unfold sourceRadialWordOperator SourceRadialLetter.operator
  exact endpoint_mul_word (fun a : SourceRadialLetter => (a.weight.symbol v).operator volume)
    (fun a => a.kind.operator Ω τ hτ) _ as hne
      (fun a ha => sourceRadialCutoff_mul_weight as a ha v)

theorem sourceRadialEdges_operator (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (as : List SourceRadialLetter) (hne : as ≠ []) :
    supportedRadialWordOperator Ω v τ hτ (sourceRadialEdges as) =
      sourceRadialWordOperator Ω v τ hτ as *
        ((sourceRadialCutoff as).symbol v).operator volume := by
  unfold supportedRadialWordOperator sourceRadialEdges
  simp only [List.map_map, Function.comp_def, SourceRadialLetter.supported,
    SupportedRadialEdge.operator]
  exact compact_word_eq_endpoint (fun a => (a.weight.symbol v).operator volume)
    (fun a => a.kind.operator Ω τ hτ) _ as hne
      (fun a ha => sourceRadialCutoff_mul_weight as a ha v)

theorem sourceRadialEdges_eq_compact_cyclic (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (as : List SourceRadialLetter) (hne : as ≠ []) :
    supportedRadialWordOperator Ω v τ hτ (sourceRadialEdges as) =
      ((sourceRadialCutoff as).symbol v).operator volume *
        sourceRadialWordOperator Ω v τ hτ as *
          ((sourceRadialCutoff as).symbol v).operator volume := by
  rw [sourceRadialWord_cutoff_left Ω v hτ as hne, sourceRadialEdges_operator Ω v hτ as hne]

theorem supportedRadialWord_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (as : List SupportedRadialEdge)
    (hne : as ≠ []) {v t : ℝ} (hs : ∀ a ∈ as, a.Enclosed v t)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (supportedRadialWordOperator Ω v τ hτ as) := by
  cases as with
  | nil => exact (hne rfl).elim
  | cons a as =>
    exact (a.isTraceClass Ω hfinite (hs a (by simp)) hτ).comp_right
      (supportedRadialWordOperator Ω v τ hτ as)

theorem sourceRadialWord_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a b : SourceRadialLetter) (as : List SourceRadialLetter) {v t : ℝ}
    (ha : v + a.weight.radius ≤ t) (hb : v + b.weight.radius ≤ t)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (sourceRadialWordOperator Ω v τ hτ (a :: b :: as)) := by
  let s : SupportedRadialEdge := ⟨a.kind, a.weight, b.weight⟩
  have hs : s.Enclosed v t := ⟨ha, hb⟩
  have hclass := ((s.isTraceClass Ω hfinite hs hτ).comp_right
    (b.kind.operator Ω τ hτ)).comp_right (sourceRadialWordOperator Ω v τ hτ as)
  simp only [← ContinuousLinearMap.mul_def] at hclass
  convert hclass using 1
  simp only [sourceRadialWordOperator, List.map_cons, List.prod_cons,
    SourceRadialLetter.operator, SupportedRadialEdge.operator, s, mul_assoc]

theorem sourceRadialEdges_trace_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a b : SourceRadialLetter) (as : List SourceRadialLetter) {v t : ℝ}
    (ha : v + a.weight.radius ≤ t) (hb : v + b.weight.radius ≤ t)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    operatorTrace (supportedRadialWordOperator Ω v τ hτ (sourceRadialEdges (a :: b :: as))) =
      operatorTrace (sourceRadialWordOperator Ω v τ hτ (a :: b :: as)) := by
  have hclass := sourceRadialWord_isTraceClass Ω hfinite a b as ha hb hτ
  rw [sourceRadialEdges_operator Ω v hτ _ (List.cons_ne_nil _ _)]
  have hc := operatorTrace_cyclic hclass
    (((sourceRadialCutoff (a :: b :: as)).symbol v).operator volume)
  change operatorTrace (((sourceRadialCutoff (a :: b :: as)).symbol v).operator volume *
      sourceRadialWordOperator Ω v τ hτ (a :: b :: as)) = _ at hc
  rw [sourceRadialWord_cutoff_left Ω v hτ _ (List.cons_ne_nil _ _)] at hc
  exact hc.symm

end HighDimensionalNeumannPolya
