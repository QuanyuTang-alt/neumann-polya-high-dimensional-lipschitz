module

public import HighDimensionalNeumannPolya.ScalarSourceTrace
public import HighDimensionalNeumannPolya.PhysicalSupportAnchor

/-!
Exact support anchors in genuine scalar source words. The anchor is
inserted between kernels and retained coefficients; the last anchor
is removed only by a trace-class cyclic identity.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {β : Type*} {d : ℕ}

def anchoredScalarSourceWordOperator (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (E : FreeL2 d →L[ℂ] FreeL2 d) (xs : List β)
    (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (xs.map (fun x => (f x).operator volume * (k x).operator Ω τ hτ * E)).prod

theorem anchoredScalarSourceWordOperator_append (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (E : FreeL2 d →L[ℂ] FreeL2 d)
    (xs ys : List β) (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind) :
    anchoredScalarSourceWordOperator Ω τ hτ E (xs ++ ys) f k =
      anchoredScalarSourceWordOperator Ω τ hτ E xs f k *
        anchoredScalarSourceWordOperator Ω τ hτ E ys f k := by
  simp only [anchoredScalarSourceWordOperator, List.map_append, List.prod_append]

theorem scalarSourceWordOperator_anchor_left (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (E : FreeL2 d →L[ℂ] FreeL2 d) (xs : List β)
    (hne : xs ≠ []) (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (hE : ∀ x ∈ xs, E * (f x).operator volume = (f x).operator volume) :
    E * scalarSourceWordOperator Ω τ hτ xs f k =
      scalarSourceWordOperator Ω τ hτ xs f k := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    simp only [scalarSourceWordOperator, List.map_cons, List.prod_cons, ← mul_assoc,
      hE x List.mem_cons_self]

theorem anchoredScalarSourceWordOperator_eq (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (E : FreeL2 d →L[ℂ] FreeL2 d) (xs : List β)
    (hne : xs ≠ []) (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (hE : ∀ x ∈ xs, E * (f x).operator volume = (f x).operator volume) :
    anchoredScalarSourceWordOperator Ω τ hτ E xs f k =
      scalarSourceWordOperator Ω τ hτ xs f k * E := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    by_cases hs : xs = []
    · subst xs
      simp only [anchoredScalarSourceWordOperator, scalarSourceWordOperator, List.map_cons,
        List.map_nil, List.prod_nil, List.prod_cons, mul_one]
    · have hEt := scalarSourceWordOperator_anchor_left Ω τ hτ E xs hs f k
        (fun y hy => hE y (List.mem_cons_of_mem x hy))
      change ((f x).operator volume * (k x).operator Ω τ hτ * E) *
        anchoredScalarSourceWordOperator Ω τ hτ E xs f k = _
      rw [ih hs (fun y hy => hE y (List.mem_cons_of_mem x hy))]
      simp only [scalarSourceWordOperator, List.map_cons, List.prod_cons] at hEt ⊢
      rw [mul_assoc, ← mul_assoc E, hEt]
      simp only [mul_assoc]

theorem anchoredScalarSourceWordOperator_trace_eq (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (E : FreeL2 d →L[ℂ] FreeL2 d) (xs : List β)
    (hne : xs ≠ []) (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (hE : ∀ x ∈ xs, E * (f x).operator volume = (f x).operator volume)
    (ht : IsTraceClass (scalarSourceWordOperator Ω τ hτ xs f k)) :
    IsTraceClass (anchoredScalarSourceWordOperator Ω τ hτ E xs f k) ∧
      operatorTrace (anchoredScalarSourceWordOperator Ω τ hτ E xs f k) =
        operatorTrace (scalarSourceWordOperator Ω τ hτ xs f k) := by
  rw [anchoredScalarSourceWordOperator_eq Ω τ hτ E xs hne f k hE]
  refine ⟨ht.comp_right E, ?_⟩
  have hc := (operatorTrace_cyclic ht E).symm
  simpa only [← ContinuousLinearMap.mul_def,
    scalarSourceWordOperator_anchor_left Ω τ hτ E xs hne f k hE] using hc

theorem anchoredScalarSourceWordOperator_isTraceClass (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (E : FreeL2 d →L[ℂ] FreeL2 d) (xs : List β)
    (hne : xs ≠ []) (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (ht : ∀ x ∈ xs, IsTraceClass ((f x).operator volume * (k x).operator Ω τ hτ * E)) :
    IsTraceClass (anchoredScalarSourceWordOperator Ω τ hτ E xs f k) := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    exact (ht x List.mem_cons_self).comp_right
      (anchoredScalarSourceWordOperator Ω τ hτ E xs f k)

theorem anchoredScalarSourceWordOperator_trace_rotate (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (E : FreeL2 d →L[ℂ] FreeL2 d)
    (before after : List β) (hne : after ≠ [])
    (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (ht : ∀ x ∈ after, IsTraceClass ((f x).operator volume * (k x).operator Ω τ hτ * E)) :
    operatorTrace (anchoredScalarSourceWordOperator Ω τ hτ E (before ++ after) f k) =
      operatorTrace (anchoredScalarSourceWordOperator Ω τ hτ E (after ++ before) f k) := by
  rw [anchoredScalarSourceWordOperator_append, anchoredScalarSourceWordOperator_append]
  exact operatorTrace_cyclic
    (anchoredScalarSourceWordOperator_isTraceClass Ω τ hτ E after hne f k ht) _

end HighDimensionalNeumannPolya
