module

public import HighDimensionalNeumannPolya.FiniteWordDescriptors
public import HighDimensionalNeumannPolya.FiniteTraceWordDifferentiation

/-!
Literal derivative insertions into finite words. Descriptors retain the
original prefix and suffix, independently of the differentiated operator.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {β A : Type*} [Ring A]

theorem firstWordDescriptors_edge (as : List β) (a : β) (ha : a ∈ as) :
    ∃ s ∈ firstWordDescriptors as, s.edge = a := by
  induction as with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨⟨[], a, bs⟩, List.mem_cons_self, rfl⟩
    · obtain ⟨s, hs, he⟩ := ih ha
      exact ⟨s.prepend b, List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨s, hs, rfl⟩), he⟩

def FirstWordDescriptor.insertion (op D : β → A) (s : FirstWordDescriptor β) : A :=
  (s.before.map op).prod * D s.edge * (s.after.map op).prod

theorem FirstWordDescriptor.insertion_prepend (op D : β → A) (a : β)
    (s : FirstWordDescriptor β) :
    (s.prepend a).insertion op D = op a * s.insertion op D := by
  simp only [insertion, prepend, List.map_cons, List.prod_cons, mul_assoc]

theorem FirstWordDescriptor.insertion_surround (op D : β → A)
    (bs cs : List β) (s : FirstWordDescriptor β) :
    (s.surround bs cs).insertion op D =
      (bs.map op).prod * s.insertion op D * (cs.map op).prod := by
  simp only [insertion, surround, List.map_append, List.prod_append, mul_assoc]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem operatorWordVariation_descriptors (op D : β → H →L[ℂ] H) (as : List β) :
    operatorWordVariation op D as =
      ((firstWordDescriptors as).map (FirstWordDescriptor.insertion op D)).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [operatorWordVariation, firstWordDescriptors, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, FirstWordDescriptor.insertion_prepend]
    change D a * operatorWord op as + op a * operatorWordVariation op D as =
      D a * operatorWord op as +
        ((firstWordDescriptors as).map (fun s => op a * s.insertion op D)).sum
    rw [ih]
    congr 1
    simpa only [mul_one, List.map_map, Function.comp_def] using
      (finiteWord_sum_sandwich (op a) 1
        ((firstWordDescriptors as).map (FirstWordDescriptor.insertion op D))).symm

end HighDimensionalNeumannPolya
