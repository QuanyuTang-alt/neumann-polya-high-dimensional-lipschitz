module

public import HighDimensionalNeumannPolya.AnchoredScalarSourceWords
public import HighDimensionalNeumannPolya.ProjectionWordConcatenation

/-!
Exact identities for closed scalar words. Support anchors are cancelled
only against actual supported coefficients. Trace identities require
trace class before any cyclic permutation.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {β : Type*} {d : ℕ}

theorem scalarSourceMarkedWord_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (m : BoundedSymbol (Point d)) (K : RadialKernelKind)
    (xs : List β) (hne : xs ≠ []) (f : β → BoundedSymbol (Point d))
    (k : β → RadialKernelKind)
    (hm : ∀ ξ, (C.symbol v).symbol ξ * m.symbol ξ = m.symbol ξ)
    (hC : ∀ x ∈ xs, ∀ ξ, (C.symbol v).symbol ξ * (f x).symbol ξ = (f x).symbol ξ) :
    IsTraceClass (m.operator volume * K.operator Ω τ hτ *
      scalarSourceWordOperator Ω τ hτ xs f k) := by
  let ys := (m, K) :: xs.map (fun x => (f x, k x))
  have hn : 2 ≤ ys.length := by
    simp only [ys, List.length_cons, List.length_map]
    have : 0 < xs.length := List.length_pos_iff.mpr hne
    omega
  have hc : ∀ y ∈ ys, ∀ ξ, (C.symbol v).symbol ξ * y.1.symbol ξ = y.1.symbol ξ := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hm
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hC x hx
  have ht := scalarSourceWordOperator_isTraceClass Ω hfinite v τ hτ C ys hn Prod.fst Prod.snd hc
  simpa only [ys, scalarSourceWordOperator, List.map_cons, List.map_map,
    Function.comp_def, List.prod_cons] using ht

theorem scalarSourceWordOperator_append (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (xs ys : List β)
    (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind) :
    scalarSourceWordOperator Ω τ hτ (xs ++ ys) f k =
      scalarSourceWordOperator Ω τ hτ xs f k *
        scalarSourceWordOperator Ω τ hτ ys f k := by
  simp only [scalarSourceWordOperator, List.map_append, List.prod_append]

theorem scalarSourceProjectionWord_eq (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List β)
    (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (letter : β → ProjectionLetter (FreeL2 d))
    (hf : ∀ x ∈ xs, (letter x).operator = (f x).operator volume)
    (hk : ∀ x ∈ xs, k x = .position) :
    projectionWord (positionProjection Ω) (xs.map letter) =
      positionProjection Ω * scalarSourceWordOperator Ω τ hτ xs f k := by
  induction xs with
  | nil => exact (mul_one _).symm
  | cons x xs ih =>
    rw [List.map_cons, projectionWord,
      ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
        (fun y hy => hk y (List.mem_cons_of_mem x hy)),
      hf x List.mem_cons_self]
    simp only [scalarSourceWordOperator, List.map_cons, List.prod_cons,
      hk x List.mem_cons_self, RadialKernelKind.operator, mul_assoc]

theorem scalarSourceProjectionWord_right (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List β) (hne : xs ≠ [])
    (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (hk : ∀ x ∈ xs, k x = .position) :
    scalarSourceWordOperator Ω τ hτ xs f k * positionProjection Ω =
      scalarSourceWordOperator Ω τ hτ xs f k := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    by_cases hs : xs = []
    · subst xs
      simp only [scalarSourceWordOperator, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, hk x List.mem_cons_self, RadialKernelKind.operator,
        mul_assoc, positionProjection_idempotent]
    · change ((f x).operator volume * (k x).operator Ω τ hτ *
        scalarSourceWordOperator Ω τ hτ xs f k) * positionProjection Ω = _
      rw [mul_assoc, ih hs (fun y hy => hk y (List.mem_cons_of_mem x hy))]
      rfl

theorem scalarSourceProjectionWord_trace_left (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List β) (hne : xs ≠ [])
    (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (hk : ∀ x ∈ xs, k x = .position)
    (ht : IsTraceClass (scalarSourceWordOperator Ω τ hτ xs f k))
    (M : FreeL2 d →L[ℂ] FreeL2 d) :
    operatorTrace (positionProjection Ω * (M * scalarSourceWordOperator Ω τ hτ xs f k)) =
      operatorTrace (M * scalarSourceWordOperator Ω τ hτ xs f k) := by
  have hc := operatorTrace_cyclic (ht.comp_left M) (positionProjection Ω)
  change operatorTrace (positionProjection Ω * (M * scalarSourceWordOperator Ω τ hτ xs f k)) =
    operatorTrace ((M * scalarSourceWordOperator Ω τ hτ xs f k) * positionProjection Ω) at hc
  rw [mul_assoc, scalarSourceProjectionWord_right Ω τ hτ xs hne f k hk] at hc
  exact hc

theorem anchoredScalarSourceWordOperator_anchor_left (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (E : FreeL2 d →L[ℂ] FreeL2 d)
    (xs : List β) (hne : xs ≠ []) (f : β → BoundedSymbol (Point d))
    (k : β → RadialKernelKind)
    (hE : ∀ x ∈ xs, E * (f x).operator volume = (f x).operator volume) :
    E * anchoredScalarSourceWordOperator Ω τ hτ E xs f k =
      anchoredScalarSourceWordOperator Ω τ hτ E xs f k := by
  rw [anchoredScalarSourceWordOperator_eq Ω τ hτ E xs hne f k hE,
    ← mul_assoc, scalarSourceWordOperator_anchor_left Ω τ hτ E xs hne f k hE]

theorem anchoredScalarSourceWordOperator_marked_eq (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (E M K : FreeL2 d →L[ℂ] FreeL2 d)
    (xs : List β) (hne : xs ≠ []) (f : β → BoundedSymbol (Point d))
    (k : β → RadialKernelKind)
    (hE : ∀ x ∈ xs, E * (f x).operator volume = (f x).operator volume) :
    (M * K * E) * anchoredScalarSourceWordOperator Ω τ hτ E xs f k =
      (M * K * scalarSourceWordOperator Ω τ hτ xs f k) * E := by
  rw [anchoredScalarSourceWordOperator_eq Ω τ hτ E xs hne f k hE,
    mul_assoc (M * K), ← mul_assoc E,
    scalarSourceWordOperator_anchor_left Ω τ hτ E xs hne f k hE]
  exact (mul_assoc _ _ _).symm

theorem anchoredScalarSourceWordOperator_marked_trace_eq (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (E M K : FreeL2 d →L[ℂ] FreeL2 d)
    (xs : List β) (hne : xs ≠ []) (f : β → BoundedSymbol (Point d))
    (k : β → RadialKernelKind)
    (hE : ∀ x ∈ xs, E * (f x).operator volume = (f x).operator volume)
    (hM : E * M = M)
    (ht : IsTraceClass (M * K * scalarSourceWordOperator Ω τ hτ xs f k)) :
    IsTraceClass ((M * K * E) * anchoredScalarSourceWordOperator Ω τ hτ E xs f k) ∧
      operatorTrace ((M * K * E) * anchoredScalarSourceWordOperator Ω τ hτ E xs f k) =
        operatorTrace (M * K * scalarSourceWordOperator Ω τ hτ xs f k) := by
  rw [anchoredScalarSourceWordOperator_marked_eq Ω τ hτ E M K xs hne f k hE]
  refine ⟨ht.comp_right E, ?_⟩
  have hc := (operatorTrace_cyclic ht E).symm
  simpa only [← ContinuousLinearMap.mul_def, ← mul_assoc, hM] using hc

theorem anchoredScalarSourceProjection_prefix (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (E : FreeL2 d →L[ℂ] FreeL2 d)
    (xs : List β) (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (letter : β → ProjectionLetter (FreeL2 d))
    (hf : ∀ x ∈ xs, (letter x).operator = (f x).operator volume)
    (hk : ∀ x ∈ xs, k x = .position)
    (hE : ∀ x ∈ xs, E * (f x).operator volume = (f x).operator volume)
    (Z : FreeL2 d →L[ℂ] FreeL2 d) (hZ : E * Z = Z) :
    (positionProjection Ω * E) * anchoredScalarSourceWordOperator Ω τ hτ E xs f k * Z =
      projectionWord (positionProjection Ω) (xs.map letter) * Z := by
  by_cases hne : xs = []
  · subst xs
    change (positionProjection Ω * E) * 1 * Z = positionProjection Ω * Z
    rw [mul_one, mul_assoc, hZ]
  · rw [anchoredScalarSourceWordOperator_eq Ω τ hτ E xs hne f k hE,
      mul_assoc (positionProjection Ω * E), mul_assoc _ E Z, hZ,
      ← mul_assoc, mul_assoc (positionProjection Ω) E,
      scalarSourceWordOperator_anchor_left Ω τ hτ E xs hne f k hE,
      ← scalarSourceProjectionWord_eq Ω τ hτ xs f k letter hf hk]

end HighDimensionalNeumannPolya
