module

public import HighDimensionalNeumannPolya.BudgetedCoefficientTraceSum
public import HighDimensionalNeumannPolya.ScalarSourceClosedWords

/-!
Exact coefficient telescoping without auxiliary scalar estimates. The
literal context keeps the original prefix, the difference coefficient,
and the approximating suffix. Trace class and integrability are supplied
by the common compact support before the trace and integral are added.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {β : Type*} {d : ℕ}

def unbudgetedCoefficientReplacement (u v : BoundedSymbol (Point d))
    (k : RadialKernelKind) : BudgetedCoefficientReplacement d where
  original := v
  approximation := u
  budget := ⟨u.bound + v.bound, 0, 0, k⟩
  original_norm_le ξ := (v.norm_le ξ).trans
    (by exact_mod_cast le_add_of_nonneg_left u.bound.coe_nonneg)
  approximation_norm_le ξ := (u.norm_le ξ).trans
    (by exact_mod_cast le_add_of_nonneg_right v.bound.coe_nonneg)

def scalarCoefficientContextWord (c : List β × β × List β)
    (u v : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind) :
    List (BoundedSymbol (Point d) × RadialKernelKind) :=
  c.1.map (fun x => (u x, k x)) ++
    (boundedSymbolSub (u c.2.1) (v c.2.1), k c.2.1) ::
      c.2.2.map (fun x => (v x, k x))

def scalarCoefficientContextRelativeTrace (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (c : List β × β × List β)
    (u v : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind) : ℂ :=
  scalarSourceRelativeTrace Ω τ hτ (scalarCoefficientContextWord c u v k) Prod.fst Prod.snd

theorem scalarCoefficientContextRelativeTrace_budgeted (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (c : List β × β × List β)
    (u v : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind) :
    budgetedSourceRelativeTrace Ω τ hτ
      (coefficientContextErrorWord
        (c.1.map (fun x => unbudgetedCoefficientReplacement (u x) (v x) (k x)),
          unbudgetedCoefficientReplacement (u c.2.1) (v c.2.1) (k c.2.1),
          c.2.2.map (fun x => unbudgetedCoefficientReplacement (u x) (v x) (k x)))) =
      scalarCoefficientContextRelativeTrace Ω τ hτ c u v k := by
  simp only [budgetedSourceRelativeTrace, scalarCoefficientContextRelativeTrace,
    scalarSourceRelativeTrace, coefficientContextErrorWord, scalarCoefficientContextWord,
    budgetedSourceWordOperator, scalarSourceWordOperator, budgetedSourceFreeCoefficient,
    budgetedSourceFreeSymbol, boundedSymbolProduct_symbol, scalarSourceFreeValue,
    BudgetedSourceLetter.operator, BudgetedSymbol.boundedSymbol, List.map_append,
    List.map_cons, List.map_map, Function.comp_def, List.prod_append, List.prod_cons,
    unbudgetedCoefficientReplacement, BudgetedCoefficientReplacement.approximationLetter,
    BudgetedCoefficientReplacement.originalLetter, BudgetedCoefficientReplacement.errorLetter,
    BudgetedCoefficientReplacement.errorSymbol]

theorem scalarCoefficientTrace_context_sum (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (w : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (xs : List β) (hn : 2 ≤ xs.length)
    (u v : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (hC : ∀ x ∈ xs, ∀ ξ, (C.symbol w).symbol ξ * (u x).symbol ξ = (u x).symbol ξ ∧
      (C.symbol w).symbol ξ * (v x).symbol ξ = (v x).symbol ξ) :
    scalarSourceRelativeTrace Ω τ hτ xs u k - scalarSourceRelativeTrace Ω τ hτ xs v k =
      ((coefficientReplacementContexts xs).map
        (fun c => scalarCoefficientContextRelativeTrace Ω τ hτ c u v k)).sum := by
  let f := fun x => unbudgetedCoefficientReplacement (u x) (v x) (k x)
  have hf : ∀ a ∈ xs.map f, ∀ ξ,
      (C.symbol w).symbol ξ * a.original.symbol ξ = a.original.symbol ξ ∧
      (C.symbol w).symbol ξ * a.approximation.symbol ξ = a.approximation.symbol ξ := by
    intro a ha ξ
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact ⟨(hC x hx ξ).2, (hC x hx ξ).1⟩
  have h := budgetedCoefficientTrace_context_sum Ω hfinite w τ hτ C (xs.map f)
    (by rw [List.length_map]; exact hn) hf
  rw [coefficientReplacementContexts_map] at h
  simp only [List.map_map, Function.comp_def] at h
  have he : ((coefficientReplacementContexts xs).map
      (fun c => budgetedSourceRelativeTrace Ω τ hτ
        (coefficientContextErrorWord (c.1.map f, f c.2.1, c.2.2.map f)))).sum =
      ((coefficientReplacementContexts xs).map
        (fun c => scalarCoefficientContextRelativeTrace Ω τ hτ c u v k)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro c _
    exact scalarCoefficientContextRelativeTrace_budgeted Ω τ hτ c u v k
  rw [he, budgetedSourceRelativeTrace_eq_scalar, budgetedSourceRelativeTrace_eq_scalar] at h
  simpa only [f, unbudgetedCoefficientReplacement,
    BudgetedCoefficientReplacement.approximationLetter,
    BudgetedCoefficientReplacement.originalLetter] using h

theorem scalarSourceWordOperator_trace_rotate_supported (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (E : FreeL2 d →L[ℂ] FreeL2 d)
    (before after : List β) (hne : after ≠ [])
    (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (hE : ∀ x ∈ before ++ after, E * (f x).operator volume = (f x).operator volume)
    (ht : IsTraceClass (scalarSourceWordOperator Ω τ hτ (before ++ after) f k))
    (hr : IsTraceClass (scalarSourceWordOperator Ω τ hτ (after ++ before) f k))
    (ha : ∀ x ∈ after, IsTraceClass ((f x).operator volume * (k x).operator Ω τ hτ * E)) :
    operatorTrace (scalarSourceWordOperator Ω τ hτ (before ++ after) f k) =
      operatorTrace (scalarSourceWordOperator Ω τ hτ (after ++ before) f k) := by
  have hbn : before ++ after ≠ [] := by
    intro h
    exact hne (List.append_eq_nil_iff.mp h).2
  have han : after ++ before ≠ [] := by
    intro h
    exact hne (List.append_eq_nil_iff.mp h).1
  have hEr : ∀ x ∈ after ++ before, E * (f x).operator volume = (f x).operator volume := by
    intro x hx
    apply hE x
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_right _ hx
    · exact List.mem_append_left _ hx
  rw [← (anchoredScalarSourceWordOperator_trace_eq Ω τ hτ E _ hbn f k hE ht).2,
    anchoredScalarSourceWordOperator_trace_rotate Ω τ hτ E before after hne f k ha]
  exact (anchoredScalarSourceWordOperator_trace_eq Ω τ hτ E _ han f k hEr hr).2

end HighDimensionalNeumannPolya
