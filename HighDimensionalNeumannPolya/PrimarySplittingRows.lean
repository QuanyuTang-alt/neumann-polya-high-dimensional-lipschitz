module

public import HighDimensionalNeumannPolya.PrimarySplittingCoordinates
public import Mathlib.Data.Finset.Card

/-!
Exact entry formulas and structural row supports for the actual primary
splitting matrix. The support is independent of the momentum variable.
Its size grows with the stage at which the output row is produced.
-/

@[expose] public noncomputable section

open scoped Matrix

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

section CornerEntries

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem primaryMatrixPad_corner_none_none (M : Matrix α α ℝ) (c s : ℝ) (a : α) :
    (primaryMatrixPad 1 M * primaryCornerRotation c s a) none none = c := by
  simp [Matrix.mul_apply, Fintype.sum_option, primaryMatrixPad, primaryCornerRotation]

theorem primaryMatrixPad_corner_none_some (M : Matrix α α ℝ) (c s : ℝ) (a j : α) :
    (primaryMatrixPad 1 M * primaryCornerRotation c s a) none (some j) =
      if j = a then s else 0 := by
  simp [Matrix.mul_apply, Fintype.sum_option, primaryMatrixPad, primaryCornerRotation]

theorem primaryMatrixPad_corner_some_none (M : Matrix α α ℝ) (c s : ℝ) (a i : α) :
    (primaryMatrixPad 1 M * primaryCornerRotation c s a) (some i) none =
      -s * M i a := by
  simp +contextual [Matrix.mul_apply, Fintype.sum_option, primaryMatrixPad,
    primaryCornerRotation, mul_ite, mul_comm]

theorem primaryMatrixPad_corner_some_some (M : Matrix α α ℝ) (c s : ℝ) (a i j : α) :
    (primaryMatrixPad 1 M * primaryCornerRotation c s a) (some i) (some j) =
      if j = a then c * M i a else M i j := by
  by_cases hj : j = a
  · subst j
    simp +contextual [Matrix.mul_apply, Fintype.sum_option, primaryMatrixPad,
      primaryCornerRotation, mul_ite, mul_comm]
  · simp only [Matrix.mul_apply, Fintype.sum_option, primaryMatrixPad, zero_mul,
      zero_add, primaryCornerRotation, hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro b _ hbj
      simp [hbj]
    · simp

end CornerEntries

def primaryRowStage : (n : ℕ) → PrimarySlots n → ℕ
  | 0, _ => 0
  | _ + 1, none => 1
  | n + 1, some i => primaryRowStage n i + 1

def primaryRowColumns : (n : ℕ) → PrimarySlots n → Finset (PrimarySlots n)
  | 0, _ => {()}
  | n + 1, none => {none, some (primaryCurrentSlot n)}
  | n + 1, some i => insert none ((primaryRowColumns n i).map Function.Embedding.some)

theorem primaryRowStage_le (n : ℕ) (i : PrimarySlots n) :
    primaryRowStage n i ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases i with
    | none => change 1 ≤ n + 1; omega
    | some i =>
      change primaryRowStage n i + 1 ≤ n + 1
      exact Nat.add_le_add_right (ih i) 1

theorem primaryCurrentSlot_mem_rowColumns (n : ℕ) (i : PrimarySlots n) :
    primaryCurrentSlot n ∈ primaryRowColumns n i := by
  cases n with
  | zero =>
    change (() : Unit) ∈ ({()} : Finset Unit)
    exact Finset.mem_singleton_self _
  | succ n =>
    cases i with
    | none =>
      change (none : Option (PrimarySlots n)) ∈ insert none {some (primaryCurrentSlot n)}
      exact Finset.mem_insert_self _ _
    | some i =>
      change (none : Option (PrimarySlots n)) ∈ insert none _
      exact Finset.mem_insert_self _ _

theorem primaryRowColumns_card (n : ℕ) (i : PrimarySlots n) :
    (primaryRowColumns n i).card = primaryRowStage n i + 1 := by
  induction n with
  | zero =>
    change ({()} : Finset Unit).card = 1
    exact Finset.card_singleton _
  | succ n ih =>
    cases i with
    | none =>
      change (insert (none : Option (PrimarySlots n))
        ({some (primaryCurrentSlot n)} : Finset (Option (PrimarySlots n)))).card = 2
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    | some i =>
      have hn : (none : Option (PrimarySlots n)) ∉
          (primaryRowColumns n i).map Function.Embedding.some := by simp
      change (insert none ((primaryRowColumns n i).map Function.Embedding.some)).card = _
      rw [Finset.card_insert_of_notMem hn, Finset.card_map, ih]
      rfl

theorem primarySplittingMatrix_zero_off_rowColumns
    (qs : List (PrimaryAngularStep d)) (y : Point d)
    (i j : PrimarySlots qs.length) (hj : j ∉ primaryRowColumns qs.length i) :
    primarySplittingMatrix qs y i j = 0 := by
  induction qs with
  | nil =>
    have h : j ∈ primaryRowColumns 0 i := by
      cases j
      exact Finset.mem_singleton_self _
    exact False.elim (hj h)
  | cons q qs ih =>
    cases i with
    | none =>
      cases j with
      | none =>
        exact False.elim (hj (primaryCurrentSlot_mem_rowColumns (qs.length + 1) none))
      | some j =>
        have hja : j ≠ primaryCurrentSlot qs.length := by
          intro h
          apply hj
          change some j ∈ insert none {some (primaryCurrentSlot qs.length)}
          rw [h]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [primarySplittingMatrix, primaryAngularCorner,
          primaryMatrixPad_corner_none_some, ite_eq_right hja]
    | some i =>
      cases j with
      | none =>
        exact False.elim (hj (primaryCurrentSlot_mem_rowColumns (qs.length + 1) (some i)))
      | some j =>
        have hj' : j ∉ primaryRowColumns qs.length i := by
          intro h
          apply hj
          change some j ∈ insert none ((primaryRowColumns qs.length i).map
            Function.Embedding.some)
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, h, rfl⟩)
        have hja : j ≠ primaryCurrentSlot qs.length :=
          fun h => hj' (h ▸ primaryCurrentSlot_mem_rowColumns _ i)
        rw [primarySplittingMatrix, primaryAngularCorner,
          primaryMatrixPad_corner_some_some, ite_eq_right hja]
        exact ih i j hj'

theorem primarySplittingMatrix_row_support_card_le
    (qs : List (PrimaryAngularStep d)) (y : Point d) (i : PrimarySlots qs.length) :
    (Finset.univ.filter (fun j => primarySplittingMatrix qs y i j ≠ 0)).card ≤
      primaryRowStage qs.length i + 1 := by
  rw [← primaryRowColumns_card]
  apply Finset.card_le_card
  intro j hj
  by_contra hj'
  exact (Finset.mem_filter.mp hj).2
    (primarySplittingMatrix_zero_off_rowColumns qs y i j hj')

end HighDimensionalNeumannPolya
