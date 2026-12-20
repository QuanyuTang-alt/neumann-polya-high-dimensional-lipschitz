module

public import HighDimensionalNeumannPolya.FiniteWordCommutators

/-!
Coordinate-independent insertion descriptors for a literal finite word.
Two different edges occur twice in the second expansion. The list of
descriptors is fixed before a momentum coordinate is chosen, allowing
coordinate sums to be evaluated before trace estimates.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {β A : Type*}

structure FirstWordDescriptor (β : Type*) where
  before : List β
  edge : β
  after : List β

def FirstWordDescriptor.prepend (a : β) (s : FirstWordDescriptor β) :
    FirstWordDescriptor β :=
  {s with before := a :: s.before}

def FirstWordDescriptor.surround (bs cs : List β) (s : FirstWordDescriptor β) :
    FirstWordDescriptor β :=
  {s with before := bs ++ s.before, after := s.after ++ cs}

def firstWordDescriptors : List β → List (FirstWordDescriptor β)
  | [] => []
  | a :: as => ⟨[], a, as⟩ :: (firstWordDescriptors as).map (.prepend a)

inductive SecondWordDescriptor (β : Type*)
  | diagonal (before : List β) (edge : β) (after : List β)
  | mixed (before : List β) (left : β) (between : List β) (right : β) (after : List β)

def SecondWordDescriptor.prepend (a : β) : SecondWordDescriptor β → SecondWordDescriptor β
  | .diagonal before edge after => .diagonal (a :: before) edge after
  | .mixed before left between right after => .mixed (a :: before) left between right after

def SecondWordDescriptor.surround (bs cs : List β) :
    SecondWordDescriptor β → SecondWordDescriptor β
  | .diagonal before edge after => .diagonal (bs ++ before) edge (after ++ cs)
  | .mixed before left between right after =>
    .mixed (bs ++ before) left between right (after ++ cs)

def FirstWordDescriptor.mix (a : β) (s : FirstWordDescriptor β) : SecondWordDescriptor β :=
  .mixed [] a s.before s.edge s.after

def secondWordDescriptors : List β → List (SecondWordDescriptor β)
  | [] => []
  | a :: as =>
    .diagonal [] a as ::
      ((firstWordDescriptors as).map (FirstWordDescriptor.mix a) ++
        (firstWordDescriptors as).map (FirstWordDescriptor.mix a) ++
          (secondWordDescriptors as).map (.prepend a))

def FirstWordDescriptor.word (s : FirstWordDescriptor β) : List β :=
  s.before ++ s.edge :: s.after

def SecondWordDescriptor.word : SecondWordDescriptor β → List β
  | .diagonal before edge after => before ++ edge :: after
  | .mixed before left between right after => before ++ left :: (between ++ right :: after)

theorem FirstWordDescriptor.word_prepend (a : β) (s : FirstWordDescriptor β) :
    (s.prepend a).word = a :: s.word := rfl

theorem FirstWordDescriptor.word_surround (bs cs : List β) (s : FirstWordDescriptor β) :
    (s.surround bs cs).word = bs ++ s.word ++ cs := by
  simp only [word, surround, List.append_assoc, List.cons_append]

theorem SecondWordDescriptor.word_prepend (a : β) (s : SecondWordDescriptor β) :
    (s.prepend a).word = a :: s.word := by
  cases s <;> rfl

theorem SecondWordDescriptor.word_surround (bs cs : List β) (s : SecondWordDescriptor β) :
    (s.surround bs cs).word = bs ++ s.word ++ cs := by
  cases s <;> simp only [word, surround, List.append_assoc, List.cons_append]

theorem FirstWordDescriptor.word_mix (a : β) (s : FirstWordDescriptor β) :
    (s.mix a).word = a :: s.word := rfl

theorem firstWordDescriptors_spec (as : List β) (s : FirstWordDescriptor β)
    (hs : s ∈ firstWordDescriptors as) : s.word = as := by
  induction as generalizing s with
  | nil => exact False.elim (List.not_mem_nil hs)
  | cons a as ih =>
    simp only [firstWordDescriptors, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨s, hs, rfl⟩
    · rfl
    · rw [FirstWordDescriptor.word_prepend, ih s hs]

theorem secondWordDescriptors_spec (as : List β) (s : SecondWordDescriptor β)
    (hs : s ∈ secondWordDescriptors as) : s.word = as := by
  induction as generalizing s with
  | nil => exact False.elim (List.not_mem_nil hs)
  | cons a as ih =>
    simp only [secondWordDescriptors, List.mem_cons, List.mem_append, List.mem_map] at hs
    rcases hs with rfl | (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩
    · rfl
    · rw [FirstWordDescriptor.word_mix, firstWordDescriptors_spec as s hs]
    · rw [FirstWordDescriptor.word_mix, firstWordDescriptors_spec as s hs]
    · rw [SecondWordDescriptor.word_prepend, ih s hs]

section Ring

variable [Ring A]

def FirstWordDescriptor.eval (op : β → A) (c : A) (s : FirstWordDescriptor β) : A :=
  (s.before.map op).prod * innerWordCommutator c (op s.edge) * (s.after.map op).prod

def SecondWordDescriptor.eval (op : β → A) (c : A) : SecondWordDescriptor β → A
  | .diagonal before edge after =>
    (before.map op).prod * innerWordCommutator c (innerWordCommutator c (op edge)) *
      (after.map op).prod
  | .mixed before left between right after =>
    (before.map op).prod * innerWordCommutator c (op left) * (between.map op).prod *
      innerWordCommutator c (op right) * (after.map op).prod

theorem FirstWordDescriptor.eval_prepend (op : β → A) (c : A) (a : β)
    (s : FirstWordDescriptor β) :
    (s.prepend a).eval op c = op a * s.eval op c := by
  simp only [eval, prepend, List.map_cons, List.prod_cons, mul_assoc]

theorem FirstWordDescriptor.eval_surround (op : β → A) (c : A)
    (bs cs : List β) (s : FirstWordDescriptor β) :
    (s.surround bs cs).eval op c = (bs.map op).prod * s.eval op c * (cs.map op).prod := by
  simp only [eval, surround, List.map_append, List.prod_append, mul_assoc]

theorem SecondWordDescriptor.eval_prepend (op : β → A) (c : A) (a : β)
    (s : SecondWordDescriptor β) :
    (s.prepend a).eval op c = op a * s.eval op c := by
  cases s <;> simp only [eval, prepend, List.map_cons, List.prod_cons, mul_assoc]

theorem SecondWordDescriptor.eval_surround (op : β → A) (c : A)
    (bs cs : List β) (s : SecondWordDescriptor β) :
    (s.surround bs cs).eval op c = (bs.map op).prod * s.eval op c * (cs.map op).prod := by
  cases s <;> simp only [eval, surround, List.map_append, List.prod_append, mul_assoc]

theorem finiteWord_sum_sandwich (L R : A) (as : List A) :
    (as.map (fun a => L * a * R)).sum = L * as.sum * R := by
  induction as with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero, zero_mul]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add, add_mul]

theorem FirstWordDescriptor.eval_mix (op : β → A) (c : A) (a : β)
    (s : FirstWordDescriptor β) :
    (s.mix a).eval op c = innerWordCommutator c (op a) * s.eval op c := by
  simp only [SecondWordDescriptor.eval, mix, eval, List.map_nil, List.prod_nil, one_mul,
    mul_assoc]

theorem firstWordDescriptors_eval (op : β → A) (c : A) (as : List β) :
    ((firstWordDescriptors as).map (FirstWordDescriptor.eval op c)) =
      firstWordInsertions c (as.map op) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [firstWordDescriptors, firstWordInsertions, List.map_cons, List.map_map,
      FirstWordDescriptor.eval, List.map_nil, List.prod_nil, one_mul]
    rw [← ih, List.map_map]
    simp only [Function.comp_def, FirstWordDescriptor.eval_prepend]

theorem secondWordDescriptors_eval (op : β → A) (c : A) (as : List β) :
    ((secondWordDescriptors as).map (SecondWordDescriptor.eval op c)) =
      secondWordInsertions c (as.map op) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [secondWordDescriptors, secondWordInsertions, List.map_cons, List.map_append,
      List.map_map, SecondWordDescriptor.eval, List.map_nil, List.prod_nil, one_mul]
    rw [← firstWordDescriptors_eval op c as, ← ih, List.map_map, List.map_map]
    simp only [Function.comp_def, FirstWordDescriptor.eval_mix,
      SecondWordDescriptor.eval_prepend]

theorem firstWordDescriptors_sum (op : β → A) (c : A) (as : List β) :
    ((firstWordDescriptors as).map (FirstWordDescriptor.eval op c)).sum =
      innerWordCommutator c (as.map op).prod := by
  rw [firstWordDescriptors_eval, firstWordInsertions_sum]

theorem secondWordDescriptors_sum (op : β → A) (c : A) (as : List β) :
    ((secondWordDescriptors as).map (SecondWordDescriptor.eval op c)).sum =
      innerWordCommutator c (innerWordCommutator c (as.map op).prod) := by
  rw [secondWordDescriptors_eval, secondWordInsertions_sum]

end Ring

theorem firstWordDescriptors_length (as : List β) :
    (firstWordDescriptors as).length = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [firstWordDescriptors, List.length_cons, List.length_map, ih]

theorem secondWordDescriptors_length (as : List β) :
    (secondWordDescriptors as).length = as.length ^ 2 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [secondWordDescriptors, List.length_cons, List.length_append, List.length_map,
      firstWordDescriptors_length, ih]
    ring

end HighDimensionalNeumannPolya
