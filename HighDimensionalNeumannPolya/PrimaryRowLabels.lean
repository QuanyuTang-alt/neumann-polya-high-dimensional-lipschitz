module

public import HighDimensionalNeumannPolya.PrimarySplittingRowIndices

/-!
Labels and processed prefixes of the literal output rows. An ordinary
row carries the signed coordinate that produced it; the final row is
central. These labels are independent of the momentum variable.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def primaryRowLabel : (qs : List (PrimaryAngularStep d)) →
    PrimarySlots qs.length → Option (PrimaryAngularStep d)
  | [], _ => none
  | q :: _, none => some q
  | _ :: qs, some i => primaryRowLabel qs i

def primaryRowPrefix : (qs : List (PrimaryAngularStep d)) →
    PrimarySlots qs.length → List (PrimaryAngularStep d)
  | [], _ => []
  | _ :: _, none => []
  | q :: qs, some i => q :: primaryRowPrefix qs i

theorem primaryRowPrefix_length (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) :
    (primaryRowPrefix qs i).length = primaryRowPosition qs.length i := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases i with
    | none => rfl
    | some i => exact congrArg (fun n => n + 1) (ih i)

theorem primaryRowPrefix_eq_take (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) :
    primaryRowPrefix qs i = qs.take (primaryRowPosition qs.length i) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases i with
    | none => rfl
    | some i =>
      change q :: primaryRowPrefix qs i =
        (q :: qs).take (primaryRowPosition qs.length i + 1)
      rw [List.take_succ_cons, ih i]

theorem primaryRowLabel_eq_getElem? (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) :
    primaryRowLabel qs i = qs[primaryRowPosition qs.length i]? := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases i with
    | none => rfl
    | some i => exact ih i

theorem primaryRowLabel_none_iff (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) :
    primaryRowLabel qs i = none ↔ i = primaryCentralSlot qs.length := by
  induction qs with
  | nil => cases i; exact iff_of_true rfl rfl
  | cons q qs ih =>
    cases i with
    | none =>
      change some q = none ↔ (none : Option (PrimarySlots qs.length)) =
        some (primaryCentralSlot qs.length)
      simp
    | some i =>
      change primaryRowLabel qs i = none ↔ some i = some (primaryCentralSlot qs.length)
      rw [Option.some.injEq, ih i]

theorem primaryRowLabel_central (qs : List (PrimaryAngularStep d)) :
    primaryRowLabel qs (primaryCentralSlot qs.length) = none :=
  (primaryRowLabel_none_iff qs _).mpr rfl

theorem primaryRowPrefix_central (qs : List (PrimaryAngularStep d)) :
    primaryRowPrefix qs (primaryCentralSlot qs.length) = qs := by
  rw [primaryRowPrefix_eq_take, primaryCentralSlot_position, List.take_length]

theorem primaryRowLabel_mem (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) {q : PrimaryAngularStep d}
    (h : primaryRowLabel qs i = some q) : q ∈ qs := by
  rw [primaryRowLabel_eq_getElem?] at h
  exact List.mem_of_getElem? h

theorem primaryOutputVector_mul (qs : List (PrimaryAngularStep d))
    (y : Point d) (v w : ℝ) (i : PrimarySlots qs.length) :
    primaryOutputVector qs y (v * w) i = v * primaryOutputVector qs y w i := by
  induction qs generalizing w with
  | nil => rfl
  | cons q qs ih =>
    cases i with
    | none => change (v * w) * _ = v * (w * _); ring
    | some i =>
      change primaryOutputVector qs y ((v * w) *
        primaryAngularFall (signedPrimaryCoordinate q y)) i =
          v * primaryOutputVector qs y
            (w * primaryAngularFall (signedPrimaryCoordinate q y)) i
      rw [mul_assoc, ih]

def primaryOutputWeight (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) (y : Point d) : ℝ :=
  primaryOutputVector qs y 1 i

theorem primaryOutputWeight_eq_label (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) (y : Point d) :
    primaryOutputWeight qs i y =
      match primaryRowLabel qs i with
      | none => primaryLowPrefix (primaryRowPrefix qs i) y
      | some q => primaryHighWeight (primaryRowPrefix qs i) q y := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases i with
    | none => simp only [primaryOutputWeight, primaryOutputVector, Option.elim'_none,
        primaryRowLabel, primaryRowPrefix, primaryHighWeight, primaryLowPrefix, one_mul]
    | some i =>
      change primaryOutputVector qs y
        (1 * primaryAngularFall (signedPrimaryCoordinate q y)) i = _
      rw [one_mul, ← mul_one (primaryAngularFall (signedPrimaryCoordinate q y)),
        primaryOutputVector_mul]
      change primaryAngularFall (signedPrimaryCoordinate q y) * primaryOutputWeight qs i y = _
      rw [ih i]
      cases h : primaryRowLabel qs i <;>
        simp only [primaryRowLabel, h, primaryRowPrefix, primaryLowPrefix, primaryHighWeight]
      ring

theorem primaryOutputWeight_ordinary (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) (q : PrimaryAngularStep d)
    (h : primaryRowLabel qs i = some q) :
    primaryOutputWeight qs i = primaryHighWeight (primaryRowPrefix qs i) q := by
  funext y
  rw [primaryOutputWeight_eq_label, h]

theorem primaryOutputWeight_central (qs : List (PrimaryAngularStep d)) :
    primaryOutputWeight qs (primaryCentralSlot qs.length) = primaryLowPrefix qs := by
  funext y
  rw [primaryOutputWeight_eq_label, primaryRowLabel_central, primaryRowPrefix_central]

theorem primarySignedRowLabel_coordinate (is : List (Fin d))
    (i : PrimarySlots (primarySignedSteps is).length) :
    (primaryRowLabel (primarySignedSteps is) i).map Prod.fst =
      is[primaryRowPosition (primarySignedSteps is).length i / 2]? := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    change (primaryRowLabel ((j, true) :: (j, false) :: primarySignedSteps is) i).map
      Prod.fst = (j :: is)[primaryRowPosition
        ((j, true) :: (j, false) :: primarySignedSteps is).length i / 2]?
    cases i with
    | none =>
      simp only [primaryRowLabel, List.length_cons, primaryRowPosition, Nat.zero_div,
        List.getElem?_cons_zero, Option.map_some]
    | some i =>
      cases i with
      | none =>
        simp only [primaryRowLabel, List.length_cons, primaryRowPosition,
          Nat.zero_add, Nat.reduceDiv, List.getElem?_cons_zero, Option.map_some]
      | some i =>
        change (primaryRowLabel (primarySignedSteps is) i).map Prod.fst =
          (j :: is)[(primaryRowPosition (primarySignedSteps is).length i + 1 + 1) / 2]?
        rw [show (primaryRowPosition (primarySignedSteps is).length i + 1 + 1) / 2 =
          primaryRowPosition (primarySignedSteps is).length i / 2 + 1 by omega]
        exact ih i

theorem primaryCompleteRowIndex_eq_coordinate {d : ℕ}
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (q : PrimaryAngularStep d)
    (h : primaryRowLabel (primarySignedSteps (List.finRange d)) i = some q) :
    primaryRowIndex (primarySignedSteps (List.finRange d)).length i = q.1.val + 1 := by
  have he := primarySignedRowLabel_coordinate (List.finRange d) i
  rw [h] at he
  change some q.1 = (List.finRange d)[
    primaryRowPosition (primarySignedSteps (List.finRange d)).length i / 2]? at he
  obtain ⟨hp, hq⟩ := List.getElem?_eq_some_iff.mp he.symm
  have hval := congrArg Fin.val hq
  simp only [List.getElem_finRange, Fin.val_cast] at hval
  exact congrArg (fun n => n + 1) hval

end HighDimensionalNeumannPolya
