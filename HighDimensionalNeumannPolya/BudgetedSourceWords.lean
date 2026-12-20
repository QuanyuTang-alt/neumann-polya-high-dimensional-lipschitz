module

public import HighDimensionalNeumannPolya.BudgetedSmallSingleDampedTrace
public import HighDimensionalNeumannPolya.SourceFrameCompactWords

/-!
Literal source words with arbitrary bounded scalar coefficients. A shared
original radial cutoff gives their compact cyclic representative, without
altering any coefficient or inserting an extra position projection.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

structure BudgetedSourceLetter (d : ℕ) where
  weight : BudgetedSymbol d
  kind : RadialKernelKind

def BudgetedSourceLetter.operator (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (a : BudgetedSourceLetter d) : FreeL2 d →L[ℂ] FreeL2 d :=
  a.weight.symbol.operator volume * a.kind.operator Ω τ hτ

def budgetedSourceWordOperator (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (as : List (BudgetedSourceLetter d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  (as.map (BudgetedSourceLetter.operator Ω τ hτ)).prod

def budgetedSourceCompactWordOperator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  (as.map (fun a => a.operator Ω τ hτ * (C.symbol v).operator volume)).prod

def budgetedSourceFreeSymbol (as : List (BudgetedSourceLetter d)) : BoundedSymbol (Point d) :=
  boundedSymbolProduct (as.map (fun a => a.weight.boundedSymbol))

def budgetedSourceFreeCoefficient (Ω : Opens (Point d))
    (as : List (BudgetedSourceLetter d)) : ℂ :=
  (domainVolume (Ω : Set (Point d)) : ℂ) * (as.map (fun a => a.kind.freeScalar)).prod

def budgetedSourceMarkedRelativeTrace (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (m : BoundedSymbol (Point d))
    (as : List (BudgetedSourceLetter d)) : ℂ :=
  operatorTrace (m.operator volume * budgetedSourceWordOperator Ω τ hτ as) -
    budgetedSourceFreeCoefficient Ω as * ∫ ξ, m.symbol ξ * (budgetedSourceFreeSymbol as).symbol ξ

theorem budgetedSourceWordOperator_append (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (as bs : List (BudgetedSourceLetter d)) :
    budgetedSourceWordOperator Ω τ hτ (as ++ bs) =
      budgetedSourceWordOperator Ω τ hτ as * budgetedSourceWordOperator Ω τ hτ bs := by
  simp only [budgetedSourceWordOperator, List.map_append, List.prod_append]

theorem budgetedSourceCompactWordOperator_eq_endpoint (Ω : Opens (Point d))
    (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) (hne : as ≠ [])
    (hC : ∀ a ∈ as, ∀ ξ, (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ =
      a.weight.symbol.symbol ξ) :
    budgetedSourceCompactWordOperator Ω v τ hτ C as =
      budgetedSourceWordOperator Ω τ hτ as * (C.symbol v).operator volume := by
  exact compact_word_eq_endpoint
    (fun a : BudgetedSourceLetter d => a.weight.symbol.operator volume)
    (fun a => a.kind.operator Ω τ hτ)
    ((C.symbol v).operator volume) as hne (fun a ha => by
      rw [← boundedSymbolMul_operator]
      exact BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (hC a ha))

set_option maxHeartbeats 800000 in
theorem budgetedSourceWordOperator_cutoff_left (Ω : Opens (Point d))
    (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) (hne : as ≠ [])
    (hC : ∀ a ∈ as, ∀ ξ, (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ =
      a.weight.symbol.symbol ξ) :
    (C.symbol v).operator volume * budgetedSourceWordOperator Ω τ hτ as =
      budgetedSourceWordOperator Ω τ hτ as := by
  exact endpoint_mul_word
    (fun a : BudgetedSourceLetter d => a.weight.symbol.operator volume)
    (fun a => a.kind.operator Ω τ hτ)
    ((C.symbol v).operator volume) as hne (fun a ha => by
      rw [← boundedSymbolMul_operator]
      exact BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (hC a ha))

theorem budgetedSourceWordOperator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (a b : BudgetedSourceLetter d) (as : List (BudgetedSourceLetter d))
    (hC : ∀ q ∈ a :: b :: as, ∀ ξ, (C.symbol v).symbol ξ * q.weight.symbol.symbol ξ =
      q.weight.symbol.symbol ξ) :
    IsTraceClass (budgetedSourceWordOperator Ω τ hτ (a :: b :: as)) := by
  let c := (C.symbol (d := d) v).operator volume
  have hc : ∀ q ∈ a :: b :: as, c * q.weight.symbol.operator volume =
      q.weight.symbol.operator volume := by
    intro q hq
    rw [← boundedSymbolMul_operator]
    exact BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (hC q hq)
  have hac : a.weight.symbol.operator volume * c = a.weight.symbol.operator volume := by
    rw [boundedSymbol_operator_mul_comm volume a.weight.symbol (C.symbol v)]
    exact hc a List.mem_cons_self
  let s : SupportedRadialEdge := ⟨a.kind, C, C⟩
  have hs : IsTraceClass (c * a.kind.operator Ω τ hτ * c) :=
    s.isTraceClass Ω hfinite ⟨le_rfl, le_rfl⟩ hτ
  have h := (hs.comp_left (a.weight.symbol.operator volume)).comp_right
    (b.weight.symbol.operator volume * b.kind.operator Ω τ hτ *
      budgetedSourceWordOperator Ω τ hτ as)
  simp only [← ContinuousLinearMap.mul_def] at h
  have he : a.weight.symbol.operator volume *
      (c * a.kind.operator Ω τ hτ * c) *
      (b.weight.symbol.operator volume * b.kind.operator Ω τ hτ *
        budgetedSourceWordOperator Ω τ hτ as) =
      budgetedSourceWordOperator Ω τ hτ (a :: b :: as) := by
    simp only [← mul_assoc]
    rw [hac, mul_assoc (a.weight.symbol.operator volume * a.kind.operator Ω τ hτ) c
      (b.weight.symbol.operator volume), hc b (List.mem_cons_of_mem a List.mem_cons_self)]
    simp only [budgetedSourceWordOperator, List.map_cons, List.prod_cons,
      BudgetedSourceLetter.operator, mul_assoc]
  exact he ▸ h

theorem budgetedSourceCompactWordOperator_marked_trace_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (a b : BudgetedSourceLetter d) (as : List (BudgetedSourceLetter d))
    (hC : ∀ q ∈ a :: b :: as, ∀ ξ, (C.symbol v).symbol ξ * q.weight.symbol.symbol ξ =
      q.weight.symbol.symbol ξ) (m : BoundedSymbol (Point d)) :
    operatorTrace (m.operator volume *
      budgetedSourceCompactWordOperator Ω v τ hτ C (a :: b :: as)) =
      operatorTrace (m.operator volume * budgetedSourceWordOperator Ω τ hτ (a :: b :: as)) := by
  have hclass := (budgetedSourceWordOperator_isTraceClass Ω hfinite v τ hτ C a b as hC).comp_left
    (m.operator volume)
  rw [budgetedSourceCompactWordOperator_eq_endpoint Ω v τ hτ C _
    (List.cons_ne_nil _ _) hC, ← mul_assoc]
  have h := operatorTrace_cyclic hclass ((C.symbol v).operator volume)
  change operatorTrace ((C.symbol v).operator volume *
    (m.operator volume * budgetedSourceWordOperator Ω τ hτ (a :: b :: as))) =
    operatorTrace ((m.operator volume * budgetedSourceWordOperator Ω τ hτ (a :: b :: as)) *
      (C.symbol v).operator volume) at h
  rw [← mul_assoc, boundedSymbol_operator_mul_comm volume (C.symbol v) m, mul_assoc,
    budgetedSourceWordOperator_cutoff_left Ω v τ hτ C _ (List.cons_ne_nil _ _) hC] at h
  exact h.symm

theorem budgetedSourceCompactWordOperator_append (Ω : Opens (Point d))
    (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (as bs : List (BudgetedSourceLetter d)) :
    budgetedSourceCompactWordOperator Ω v τ hτ C (as ++ bs) =
      budgetedSourceCompactWordOperator Ω v τ hτ C as *
        budgetedSourceCompactWordOperator Ω v τ hτ C bs := by
  simp only [budgetedSourceCompactWordOperator, List.map_append, List.prod_append]

theorem budgetedSourceCompactWordOperator_marked_trace_eq_of_length (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) (hn : 2 ≤ as.length)
    (hC : ∀ q ∈ as, ∀ ξ, (C.symbol v).symbol ξ * q.weight.symbol.symbol ξ =
      q.weight.symbol.symbol ξ) (m : BoundedSymbol (Point d)) :
    operatorTrace (m.operator volume * budgetedSourceCompactWordOperator Ω v τ hτ C as) =
      operatorTrace (m.operator volume * budgetedSourceWordOperator Ω τ hτ as) := by
  cases as with
  | nil => simp only [List.length_nil] at hn; omega
  | cons a as =>
    cases as with
    | nil => simp only [List.length_cons, List.length_nil] at hn; omega
    | cons b as =>
      exact budgetedSourceCompactWordOperator_marked_trace_eq Ω hfinite v τ hτ C a b as hC m

theorem budgetedSourceFreeSymbol_supported (v : ℝ) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) (hne : as ≠ [])
    (hC : ∀ a ∈ as, ∀ ξ, (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ =
      a.weight.symbol.symbol ξ) {t : ℝ} (hCt : v + C.radius ≤ t) :
    ∀ ξ : Point d, (frozenFrequencyRadius 0 ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ →
      (budgetedSourceFreeSymbol as).symbol ξ = 0 := by
  cases as with
  | nil => exact (hne rfl).elim
  | cons a as =>
    intro ξ hξ
    have hx : shellX d t ξ < 0 := by
      rw [← frozenXSymbol_zero_eq_shellX]
      exact frozenXSymbol_neg_outside 0 ((d : ℝ) / 2) t ξ hξ
    have hzero := C.symbol_supported hCt ξ hx
    have ha := hC a List.mem_cons_self ξ
    rw [hzero, zero_mul] at ha
    change a.weight.symbol.symbol ξ * _ = 0
    rw [← ha, zero_mul]

theorem boundedSymbol_integrable_of_compact_support (n : BoundedSymbol (Point d)) (R : ℝ)
    (hz : ∀ ξ, ξ ∉ Metric.closedBall 0 R → n.symbol ξ = 0) :
    Integrable n.symbol := by
  let K : Set (Point d) := Metric.closedBall 0 R
  have hi : Integrable (K.indicator (fun _ => (n.bound : ℝ))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  apply hi.mono'
  · exact n.measurable.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      by_cases hξ : ξ ∈ K
      · rw [indicator_of_mem hξ]
        exact n.norm_le ξ
      · rw [hz ξ hξ, norm_zero, indicator_of_notMem hξ]

theorem budgetedSourceMarkedFree_integrable (v : ℝ) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) (hne : as ≠ [])
    (hC : ∀ a ∈ as, ∀ ξ, (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ =
      a.weight.symbol.symbol ξ) (m : BoundedSymbol (Point d)) :
    Integrable (fun ξ => m.symbol ξ * (budgetedSourceFreeSymbol as).symbol ξ) := by
  let n := boundedSymbolMul m (budgetedSourceFreeSymbol as)
  let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) (v + C.radius)
  have hs : ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ → n.symbol ξ = 0 := by
    intro ξ hξ
    change m.symbol ξ * (budgetedSourceFreeSymbol as).symbol ξ = 0
    rw [budgetedSourceFreeSymbol_supported v C as hne hC le_rfl ξ hξ, mul_zero]
  exact boundedSymbol_integrable_of_compact_support n R (by
    intro ξ hξ
    apply hs ξ
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)

end HighDimensionalNeumannPolya
