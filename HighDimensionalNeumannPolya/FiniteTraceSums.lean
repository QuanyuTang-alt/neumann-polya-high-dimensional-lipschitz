module

public import HighDimensionalNeumannPolya.SupportedRadialEdges

/-! Finite trace linearity and interchange of literal list and coordinate sums. -/

@[expose] public noncomputable section

open TopologicalSpace
open scoped BigOperators

namespace HighDimensionalNeumannPolya

variable {β ι A : Type*}

theorem list_sum_coordinate_sum [AddCommMonoid A] [Fintype ι]
    (as : List β) (f : β → ι → A) :
    (as.map (fun a => ∑ i, f a i)).sum = ∑ i, (as.map (fun a => f a i)).sum := by
  induction as with
  | nil => simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem finiteTrace_zero : operatorTrace (0 : H →L[ℂ] H) = 0 := by
  simpa only [zero_smul, zero_mul] using
    operatorTrace_smul (isTraceClass_zero (H := H) (K := H)) (0 : ℂ)

theorem operatorTrace_list_sum (as : List β) (f : β → H →L[ℂ] H)
    (hf : ∀ a ∈ as, IsTraceClass (f a)) :
    IsTraceClass (as.map f).sum ∧
      operatorTrace (as.map f).sum = (as.map (fun a => operatorTrace (f a))).sum := by
  induction as with
  | nil => exact ⟨isTraceClass_zero, finiteTrace_zero⟩
  | cons a as ih =>
    have ha : IsTraceClass (f a) := hf a (List.mem_cons_self)
    have ht := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    refine ⟨ha.add ht.1, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    rw [operatorTrace_add ha ht.1, ht.2]

theorem operatorTrace_finset_sum (s : Finset ι) (f : ι → H →L[ℂ] H)
    (hf : ∀ i ∈ s, IsTraceClass (f i)) :
    IsTraceClass (∑ i ∈ s, f i) ∧
      operatorTrace (∑ i ∈ s, f i) = ∑ i ∈ s, operatorTrace (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (show IsTraceClass (0 : H →L[ℂ] H) ∧ operatorTrace (0 : H →L[ℂ] H) = 0 from
        ⟨isTraceClass_zero, finiteTrace_zero⟩)
  | @insert i s hi ih =>
    have ha := hf i (Finset.mem_insert_self _ _)
    have ht := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨ha.add ht.1, by rw [operatorTrace_add ha ht.1, ht.2]⟩

theorem operatorTrace_fintype_sum [Fintype ι] (f : ι → H →L[ℂ] H)
    (hf : ∀ i, IsTraceClass (f i)) :
    IsTraceClass (∑ i, f i) ∧ operatorTrace (∑ i, f i) = ∑ i, operatorTrace (f i) :=
  operatorTrace_finset_sum Finset.univ f (fun i _ => hf i)

theorem list_trace_bound (as : List β) (f : β → H →L[ℂ] H) (C : β → ℝ) (B : ℝ)
    (hf : ∀ a ∈ as, IsTraceClass (f a) ∧ ‖operatorTrace (f a)‖ ≤ C a * B) :
    IsTraceClass (as.map f).sum ∧
      (as.map (fun a => ‖operatorTrace (f a)‖)).sum ≤ (as.map C).sum * B ∧
      ‖operatorTrace (as.map f).sum‖ ≤ (as.map C).sum * B := by
  induction as with
  | nil =>
    simp only [List.map_nil, List.sum_nil, zero_mul, finiteTrace_zero, norm_zero]
    exact ⟨isTraceClass_zero, le_rfl, le_rfl⟩
  | cons a as ih =>
    have ha := hf a List.mem_cons_self
    have ht := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    simp only [List.map_cons, List.sum_cons, add_mul]
    refine ⟨ha.1.add ht.1, add_le_add ha.2 ht.2.1, ?_⟩
    rw [operatorTrace_add ha.1 ht.1]
    exact (norm_add_le _ _).trans (add_le_add ha.2 ht.2.2)

end HighDimensionalNeumannPolya
