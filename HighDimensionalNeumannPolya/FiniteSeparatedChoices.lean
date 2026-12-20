module

public import HighDimensionalNeumannPolya.FiniteCoefficientContexts

/-!
The finite Cartesian expansion of all coefficients of an ordered word.
Every choice keeps precisely one term at every original vertex, in order.
Empty coefficient sums are allowed and give an empty expansion.
-/

@[expose] public section

namespace HighDimensionalNeumannPolya

variable {α β γ A : Type*}

def separatedCoefficientChoices : List (List α) → List (List α)
  | [] => [[]]
  | as :: ass => as.flatMap (fun a =>
      (separatedCoefficientChoices ass).map (List.cons a))

theorem separatedCoefficientChoices_length (ass : List (List α))
    (xs : List α) (hx : xs ∈ separatedCoefficientChoices ass) :
    xs.length = ass.length := by
  induction ass generalizing xs with
  | nil =>
    have he : xs = [] := List.mem_singleton.mp hx
    rw [he]
    rfl
  | cons as ass ih =>
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hx
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp ha
    exact congrArg Nat.succ (ih ys hy)

theorem separatedCoefficientChoices_preserves_projection (xs : List β)
    (as : β → List α) (f : α → γ) (g : β → γ)
    (h : ∀ x ∈ xs, ∀ a ∈ as x, f a = g x)
    (ys : List α) (hy : ys ∈ separatedCoefficientChoices (xs.map as)) :
    ys.map f = xs.map g := by
  induction xs generalizing ys with
  | nil =>
    have he : ys = [] := List.mem_singleton.mp hy
    rw [he]
    rfl
  | cons x xs ih =>
    obtain ⟨a, ha, hys⟩ := List.mem_flatMap.mp hy
    obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp hys
    rw [List.map_cons, List.map_cons, h x List.mem_cons_self a ha,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy)) zs hz]

theorem exists_common_list_nat_threshold (xs : List α) (P : α → ℕ → Prop)
    (hmono : ∀ x, ∀ D E, D ≤ E → P x D → P x E)
    (h : ∀ x ∈ xs, ∃ D, P x D) :
    ∃ D, ∀ x ∈ xs, P x D := by
  induction xs with
  | nil => exact ⟨0, fun x hx => (List.not_mem_nil hx).elim⟩
  | cons x xs ih =>
    obtain ⟨D, hD⟩ := h x List.mem_cons_self
    obtain ⟨E, hE⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    refine ⟨max D E, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hmono y D _ (le_max_left _ _) hD
    · exact hmono y E _ (le_max_right _ _) (hE y hy)

section Add

variable [AddMonoid A]

theorem list_sum_map_flatMap (xs : List α) (ys : α → List β) (f : β → A) :
    ((xs.flatMap ys).map f).sum =
      (xs.map (fun x => ((ys x).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

end Add

section Semiring

variable [Semiring A]

theorem separatedCoefficientChoices_prod_sum (ass : List (List α)) (f : α → A) :
    ((separatedCoefficientChoices ass).map (fun xs => (xs.map f).prod)).sum =
      (ass.map (fun as => (as.map f).sum)).prod := by
  induction ass with
  | nil => simp only [separatedCoefficientChoices, List.map_cons, List.map_nil,
      List.prod_nil, List.sum_cons, List.sum_nil, add_zero]
  | cons as ass ih =>
    rw [separatedCoefficientChoices, list_sum_map_flatMap]
    simp_rw [List.map_map, Function.comp_def, List.map_cons, List.prod_cons,
      List.sum_map_mul_left, ih]
    rw [List.sum_map_mul_right]

end Semiring

end HighDimensionalNeumannPolya
