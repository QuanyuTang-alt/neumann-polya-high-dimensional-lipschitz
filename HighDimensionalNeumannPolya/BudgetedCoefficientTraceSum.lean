module

public import HighDimensionalNeumannPolya.BudgetedCoefficientReplacement

/-!
Exact telescoping of the genuine relative trace of a finite source word.
Trace class and free integrability are established before either sum is
interchanged with the trace or the integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

section ListIntegration

variable {β X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem integrable_list_map_sum (bs : List β) (f : β → X → ℂ)
    (hf : ∀ b ∈ bs, Integrable (f b) μ) :
    Integrable (fun x => (bs.map (fun b => f b x)).sum) μ := by
  induction bs with
  | nil => exact integrable_zero _ _ _
  | cons b bs ih =>
    exact (hf b List.mem_cons_self).add (ih (fun a ha => hf a (List.mem_cons_of_mem b ha)))

theorem integral_list_map_sum (bs : List β) (f : β → X → ℂ)
    (hf : ∀ b ∈ bs, Integrable (f b) μ) :
    (∫ x, (bs.map (fun b => f b x)).sum ∂μ) = (bs.map (fun b => ∫ x, f b x ∂μ)).sum := by
  induction bs with
  | nil => simp only [List.map_nil, List.sum_nil, integral_zero]
  | cons b bs ih =>
    have ht := fun a ha => hf a (List.mem_cons_of_mem b ha)
    have hi := integrable_list_map_sum μ bs f ht
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (hf b List.mem_cons_self) hi, ih ht]

theorem complex_list_sum_sub (bs : List β) (f g : β → ℂ) :
    (bs.map (fun b => f b - g b)).sum = (bs.map f).sum - (bs.map g).sum := by
  induction bs with
  | nil => simp only [List.map_nil, List.sum_nil, sub_self]
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

end ListIntegration

variable {d : ℕ}

theorem BudgetedCoefficientReplacement.originals_cutoff (C : CompactRadialProfile) (v : ℝ)
    (as : List (BudgetedCoefficientReplacement d))
    (hC : ∀ a ∈ as, ∀ ξ, (C.symbol v).symbol ξ * a.original.symbol ξ = a.original.symbol ξ ∧
      (C.symbol v).symbol ξ * a.approximation.symbol ξ = a.approximation.symbol ξ) :
    ∀ a ∈ as.map BudgetedCoefficientReplacement.originalLetter, ∀ ξ,
      (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ = a.weight.symbol.symbol ξ := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact fun ξ => (hC b hb ξ).1

theorem BudgetedCoefficientReplacement.approximations_cutoff (C : CompactRadialProfile) (v : ℝ)
    (as : List (BudgetedCoefficientReplacement d))
    (hC : ∀ a ∈ as, ∀ ξ, (C.symbol v).symbol ξ * a.original.symbol ξ = a.original.symbol ξ ∧
      (C.symbol v).symbol ξ * a.approximation.symbol ξ = a.approximation.symbol ξ) :
    ∀ a ∈ as.map BudgetedCoefficientReplacement.approximationLetter, ∀ ξ,
      (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ = a.weight.symbol.symbol ξ := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact fun ξ => (hC b hb ξ).2

theorem budgetedSourceFree_integrable (v : ℝ) (C : CompactRadialProfile)
    (as : List (BudgetedSourceLetter d)) (hne : as ≠ [])
    (hC : ∀ a ∈ as, ∀ ξ, (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ =
      a.weight.symbol.symbol ξ) :
    Integrable (budgetedSourceFreeSymbol as).symbol := by
  have hi := budgetedSourceMarkedFree_integrable v C as hne hC boundedSymbolOne
  simpa only [boundedSymbolOne, one_mul] using hi

theorem budgetedCoefficientTrace_context_sum (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile)
    (as : List (BudgetedCoefficientReplacement d)) (hn : 2 ≤ as.length)
    (hC : ∀ a ∈ as, ∀ ξ, (C.symbol v).symbol ξ * a.original.symbol ξ = a.original.symbol ξ ∧
      (C.symbol v).symbol ξ * a.approximation.symbol ξ = a.approximation.symbol ξ) :
    budgetedSourceRelativeTrace Ω τ hτ (as.map BudgetedCoefficientReplacement.approximationLetter) -
      budgetedSourceRelativeTrace Ω τ hτ (as.map BudgetedCoefficientReplacement.originalLetter) =
    ((coefficientReplacementContexts as).map
      (fun c => budgetedSourceRelativeTrace Ω τ hτ (coefficientContextErrorWord c))).sum := by
  let bs := coefficientReplacementContexts as
  have hctx (c) (hc : c ∈ bs) := coefficientReplacementContexts_decomposition as c hc
  have hCc (c) (hc : c ∈ bs) := coefficientContextErrorWord_cutoff C v c (hctx c hc ▸ hC)
  have hnc (c) (hc : c ∈ bs) : 2 ≤ (coefficientContextErrorWord c).length := by
    rw [coefficientContextErrorWord_length, ← hctx c hc]
    exact hn
  have hne (ls : List (BudgetedSourceLetter d)) (hls : 2 ≤ ls.length) : ls ≠ [] := by
    intro h
    rw [h, List.length_nil] at hls
    omega
  have htc (c) (hc : c ∈ bs) : IsTraceClass (coefficientContextOperator Ω τ hτ c) := by
    rw [← coefficientContextErrorWord_operator]
    exact budgetedSourceWordOperator_isTraceClass_of_length Ω hfinite v τ hτ C _ (hnc c hc) (hCc c hc)
  have hic (c) (hc : c ∈ bs) : Integrable (coefficientContextFreeValue c) := by
    rw [← funext (coefficientContextErrorWord_freeValue c)]
    exact budgetedSourceFree_integrable v C _ (hne _ (hnc c hc)) (hCc c hc)
  have hCo := BudgetedCoefficientReplacement.originals_cutoff C v as hC
  have hCa := BudgetedCoefficientReplacement.approximations_cutoff C v as hC
  have hno : 2 ≤ (as.map BudgetedCoefficientReplacement.originalLetter).length := by
    rw [List.length_map]; exact hn
  have hna : 2 ≤ (as.map BudgetedCoefficientReplacement.approximationLetter).length := by
    rw [List.length_map]; exact hn
  have hto := budgetedSourceWordOperator_isTraceClass_of_length Ω hfinite v τ hτ C _ hno hCo
  have hta := budgetedSourceWordOperator_isTraceClass_of_length Ω hfinite v τ hτ C _ hna hCa
  have hio := budgetedSourceFree_integrable v C _ (hne _ hno) hCo
  have hia := budgetedSourceFree_integrable v C _ (hne _ hna) hCa
  have hop :
      budgetedSourceWordOperator Ω τ hτ (as.map BudgetedCoefficientReplacement.approximationLetter) -
        budgetedSourceWordOperator Ω τ hτ (as.map BudgetedCoefficientReplacement.originalLetter) =
      (bs.map (coefficientContextOperator Ω τ hτ)).sum := by
    change _ = (bs.map
      (coefficientContextTerm
        (fun a : BudgetedCoefficientReplacement d => a.approximationLetter.operator Ω τ hτ)
        (fun a => a.originalLetter.operator Ω τ hτ))).sum
    simpa only [budgetedSourceWordOperator, List.map_map, Function.comp_def,
      bs] using
      (coefficientContextTerms_sum
        (fun a : BudgetedCoefficientReplacement d => a.approximationLetter.operator Ω τ hτ)
        (fun a => a.originalLetter.operator Ω τ hτ) as).symm
  have htr :
      operatorTrace (budgetedSourceWordOperator Ω τ hτ
        (as.map BudgetedCoefficientReplacement.approximationLetter)) -
      operatorTrace (budgetedSourceWordOperator Ω τ hτ
        (as.map BudgetedCoefficientReplacement.originalLetter)) =
      (bs.map (fun c => operatorTrace (coefficientContextOperator Ω τ hτ c))).sum := by
    rw [← operatorTrace_sub hta hto, hop, (operatorTrace_list_sum bs _ htc).2]
  have hfv (ξ : Point d) :
      (budgetedSourceFreeSymbol (as.map BudgetedCoefficientReplacement.approximationLetter)).symbol ξ -
      (budgetedSourceFreeSymbol (as.map BudgetedCoefficientReplacement.originalLetter)).symbol ξ =
      (bs.map (fun c => coefficientContextFreeValue c ξ)).sum := by
    simpa only [budgetedSourceFreeSymbol, boundedSymbolProduct_symbol, List.map_map,
      Function.comp_def, BudgetedSymbol.boundedSymbol,
      BudgetedCoefficientReplacement.originalLetter,
      BudgetedCoefficientReplacement.approximationLetter, coefficientContextFreeValue] using
      (coefficientContextTerms_sum (fun a : BudgetedCoefficientReplacement d => a.approximation.symbol ξ)
        (fun a => a.original.symbol ξ) as).symm
  have hi :
      (∫ ξ, (budgetedSourceFreeSymbol
        (as.map BudgetedCoefficientReplacement.approximationLetter)).symbol ξ) -
      (∫ ξ, (budgetedSourceFreeSymbol
        (as.map BudgetedCoefficientReplacement.originalLetter)).symbol ξ) =
      (bs.map (fun c => ∫ ξ, coefficientContextFreeValue c ξ)).sum := by
    rw [← integral_sub hia hio]
    simp_rw [hfv]
    exact integral_list_map_sum volume bs _ hic
  have hfree :
      budgetedSourceFreeCoefficient Ω (as.map BudgetedCoefficientReplacement.approximationLetter) =
        budgetedSourceFreeCoefficient Ω (as.map BudgetedCoefficientReplacement.originalLetter) := by
    simp only [budgetedSourceFreeCoefficient, List.map_map, Function.comp_def,
      BudgetedCoefficientReplacement.originalLetter, BudgetedCoefficientReplacement.approximationLetter]
  have hfc (c) (hc : c ∈ bs) :
      budgetedSourceFreeCoefficient Ω (coefficientContextErrorWord c) =
        budgetedSourceFreeCoefficient Ω (as.map BudgetedCoefficientReplacement.originalLetter) := by
    rw [coefficientContextErrorWord_freeCoefficient, ← hctx c hc]
  have hr :
      (bs.map (fun c => budgetedSourceRelativeTrace Ω τ hτ (coefficientContextErrorWord c))).sum =
      (bs.map (fun c => operatorTrace (coefficientContextOperator Ω τ hτ c))).sum -
      budgetedSourceFreeCoefficient Ω (as.map BudgetedCoefficientReplacement.originalLetter) *
        (bs.map (fun c => ∫ ξ, coefficientContextFreeValue c ξ)).sum := by
    have he : bs.map (fun c => budgetedSourceRelativeTrace Ω τ hτ (coefficientContextErrorWord c)) =
        bs.map (fun c => operatorTrace (coefficientContextOperator Ω τ hτ c) -
          budgetedSourceFreeCoefficient Ω (as.map BudgetedCoefficientReplacement.originalLetter) *
            ∫ ξ, coefficientContextFreeValue c ξ) := by
      apply List.map_congr_left
      intro c hc
      unfold budgetedSourceRelativeTrace
      rw [coefficientContextErrorWord_operator, hfc c hc]
      simp_rw [coefficientContextErrorWord_freeValue]
    rw [he, complex_list_sum_sub, List.sum_map_mul_left]
  rw [hr]
  unfold budgetedSourceRelativeTrace
  rw [hfree, ← htr, ← hi]
  ring

end HighDimensionalNeumannPolya
