module

public import HighDimensionalNeumannPolya.FiniteCoefficientTelescoping

/-!
The original prefix, the replaced vertex and the approximating suffix of
each finite telescoping summand. Contexts retain the original word exactly.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {β A : Type*}

def coefficientReplacementContexts : List β → List (List β × β × List β)
  | [] => []
  | a :: as => ([], a, as) ::
      (coefficientReplacementContexts as).map (fun c => (a :: c.1, c.2.1, c.2.2))

theorem coefficientReplacementContexts_decomposition (as : List β)
    (c : List β × β × List β) (hc : c ∈ coefficientReplacementContexts as) :
    as = c.1 ++ c.2.1 :: c.2.2 := by
  induction as generalizing c with
  | nil => exact (List.not_mem_nil hc).elim
  | cons a as ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      exact congrArg (List.cons a) (ih b hb)

theorem coefficientReplacementContexts_map (f : β → A) (as : List β) :
    coefficientReplacementContexts (as.map f) =
      (coefficientReplacementContexts as).map
        (fun c => (c.1.map f, f c.2.1, c.2.2.map f)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, coefficientReplacementContexts, ih, List.map_map,
      Function.comp_def, List.map_cons, List.map_nil]

theorem coefficientReplacementContexts_length (as : List β) :
    (coefficientReplacementContexts as).length = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [coefficientReplacementContexts, List.length_cons, List.length_map, ih]

theorem exists_common_list_bound (as : List β) (P : β → ℝ → Prop)
    (hmono : ∀ a, ∀ K L, K ≤ L → P a K → P a L)
    (h : ∀ a ∈ as, ∃ K : ℝ, 0 ≤ K ∧ P a K) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a ∈ as, P a K := by
  induction as with
  | nil => exact ⟨0, le_rfl, fun a ha => (List.not_mem_nil ha).elim⟩
  | cons a as ih =>
    obtain ⟨K, hK, ha⟩ := h a List.mem_cons_self
    obtain ⟨L, hL, ht⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    refine ⟨max K L, hK.trans (le_max_left _ _), ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hmono b K _ (le_max_left _ _) ha
    · exact hmono b L _ (le_max_right _ _) (ht b hb)

section Ring

variable [Ring A]

def coefficientContextTerm (u v : β → A) (c : List β × β × List β) : A :=
  (c.1.map u).prod * (u c.2.1 - v c.2.1) * (c.2.2.map v).prod

theorem coefficientReplacementTerms_eq_contexts (u v : β → A) (as : List β) :
    coefficientReplacementTerms u v as =
      (coefficientReplacementContexts as).map (coefficientContextTerm u v) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [coefficientReplacementTerms, coefficientReplacementContexts, ih,
      List.map_cons, List.map_map, Function.comp_def, coefficientContextTerm,
      List.map_cons, List.map_nil, List.prod_nil, List.prod_cons, one_mul, mul_assoc]

theorem coefficientContextTerms_sum (u v : β → A) (as : List β) :
    ((coefficientReplacementContexts as).map (coefficientContextTerm u v)).sum =
      (as.map u).prod - (as.map v).prod := by
  rw [← coefficientReplacementTerms_eq_contexts]
  exact coefficientReplacementTerms_sum u v as

end Ring

end HighDimensionalNeumannPolya
