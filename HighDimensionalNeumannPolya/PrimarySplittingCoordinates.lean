module

public import HighDimensionalNeumannPolya.PrimarySplittingMatrix

/-!
The recursively indexed matrix has exactly the original classical
input and output lists. This identifies the entire smooth matrix
conjugation with the sequential high/low splitting, including the
original input and every fresh auxiliary input.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def primarySlotList : (n : ℕ) → List (PrimarySlots n)
  | 0 => [()]
  | n + 1 => none :: (primarySlotList n).map some

theorem primarySlotList_current (n : ℕ) :
    primarySlotList n = primaryCurrentSlot n :: (primarySlotList n).tail := by
  cases n <;> rfl

theorem primarySlotList_tail_ne_current {n : ℕ} {i : PrimarySlots n}
    (hi : i ∈ (primarySlotList n).tail) : i ≠ primaryCurrentSlot n := by
  cases n with
  | zero =>
    change i ∈ ([] : List (PrimarySlots 0)) at hi
    exact False.elim (List.not_mem_nil hi)
  | succ n =>
    change i ∈ (primarySlotList n).map some at hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact Option.some_ne_none _

theorem primarySlotList_length (n : ℕ) : (primarySlotList n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (none :: (primarySlotList n).map some).length = _
    rw [List.length_cons, List.length_map, ih]

theorem primarySlotList_mem (n : ℕ) (i : PrimarySlots n) : i ∈ primarySlotList n := by
  induction n with
  | zero => cases i; exact List.mem_cons_self
  | succ n ih =>
    cases i with
    | none => exact List.mem_cons_self
    | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, ih i, rfl⟩)

theorem primaryInputVector_list (qs : List (PrimaryAngularStep d)) (y : Point d) (v : ℝ) :
    (primarySlotList qs.length).map (primaryInputVector qs y v) =
      primaryInputValues qs y v := by
  induction qs generalizing v with
  | nil => rfl
  | cons q qs ih =>
    let u := signedPrimaryCoordinate q y
    let low := v * primaryAngularFall u
    let aux := v * primaryAngularRise u * primaryAngularFall u
    change (none :: (primarySlotList qs.length).map some).map
      (primaryCornerInput u v (primaryCurrentSlot qs.length) (primaryInputVector qs y low)) =
        v :: aux :: (primaryInputValues qs y low).tail
    rw [List.map_cons, List.map_map]
    change v :: (primarySlotList qs.length).map
      (fun i => if i = primaryCurrentSlot qs.length then aux else primaryInputVector qs y low i) =
        v :: aux :: (primaryInputValues qs y low).tail
    rw [primarySlotList_current qs.length]
    simp only [List.map_cons, ↓reduceIte]
    have ht : ((primarySlotList qs.length).tail.map
        (fun i => if i = primaryCurrentSlot qs.length then aux else primaryInputVector qs y low i)) =
        (primaryInputValues qs y low).tail := by
      rw [← ih low, ← List.map_tail]
      apply List.map_congr_left
      intro i hi
      exact ite_eq_right (primarySlotList_tail_ne_current hi)
    rw [ht]

theorem primaryOutputVector_list (qs : List (PrimaryAngularStep d)) (y : Point d) (v : ℝ) :
    (primarySlotList qs.length).map (primaryOutputVector qs y v) =
      primaryOutputValues qs y v := by
  induction qs generalizing v with
  | nil => rfl
  | cons q qs ih =>
    change (none :: (primarySlotList qs.length).map some).map
      (Option.elim' (v * primaryAngularRise (signedPrimaryCoordinate q y))
        (primaryOutputVector qs y (v * primaryAngularFall (signedPrimaryCoordinate q y)))) =
      (v * primaryAngularRise (signedPrimaryCoordinate q y)) ::
        primaryOutputValues qs y (v * primaryAngularFall (signedPrimaryCoordinate q y))
    rw [List.map_cons, List.map_map]
    change (v * primaryAngularRise (signedPrimaryCoordinate q y)) ::
      (primarySlotList qs.length).map
        (primaryOutputVector qs y (v * primaryAngularFall (signedPrimaryCoordinate q y))) =
      (v * primaryAngularRise (signedPrimaryCoordinate q y)) ::
        primaryOutputValues qs y (v * primaryAngularFall (signedPrimaryCoordinate q y))
    rw [ih]

theorem primarySplittingVector_perm (qs : List (PrimaryAngularStep d)) (y : Point d) (v : ℝ) :
    ((primarySlotList qs.length).map (primaryInputVector qs y v)).Perm
      ((primarySlotList qs.length).map (primaryOutputVector qs y v)) := by
  rw [primaryInputVector_list, primaryOutputVector_list]
  exact primaryInputValues_perm_output qs y v

theorem primarySplittingVector_filter_count (qs : List (PrimaryAngularStep d))
    (y : Point d) (v : ℝ) (p : ℝ → Bool) :
    (((primarySlotList qs.length).map (primaryInputVector qs y v)).filter p).length =
      (((primarySlotList qs.length).map (primaryOutputVector qs y v)).filter p).length :=
  ((primarySplittingVector_perm qs y v).filter p).length_eq

end HighDimensionalNeumannPolya
