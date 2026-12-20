module

public import HighDimensionalNeumannPolya.PrimaryRowLabels

/-!
The complete signed sequence has exactly the manuscript's ordinary
weights and central weight. In particular its actual labels, rather
than only a rank enumeration, determine the row index.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem primarySignedSteps_take_even (is : List (Fin d)) (k : ℕ) :
    (primarySignedSteps is).take (2 * k) = primarySignedSteps (is.take k) := by
  induction is generalizing k with
  | nil => simp [primarySignedSteps]
  | cons j is ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change ((j, true) :: (j, false) :: primarySignedSteps is).take (2 * (k + 1)) = _
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      simp only [List.take_succ_cons]
      rw [ih k]
      rfl

theorem primarySignedSteps_take_odd (is : List (Fin d)) (k : ℕ) :
    (primarySignedSteps is).take (2 * k + 1) =
      primarySignedSteps (is.take k) ++
        (is[k]?).toList.map (fun j => (j, true)) := by
  induction is generalizing k with
  | nil => simp [primarySignedSteps]
  | cons j is ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change ((j, true) :: (j, false) :: primarySignedSteps is).take (2 * (k + 1) + 1) = _
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]
      simp only [List.take_succ_cons]
      rw [ih k]
      rfl

theorem primarySignedSteps_getElem?_even (is : List (Fin d)) (k : ℕ) :
    (primarySignedSteps is)[2 * k]? = (is[k]?).map (fun j => (j, true)) := by
  induction is generalizing k with
  | nil => rfl
  | cons j is ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change ((j, true) :: (j, false) :: primarySignedSteps is)[2 * (k + 1)]? = _
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      exact ih k

theorem primarySignedSteps_getElem?_odd (is : List (Fin d)) (k : ℕ) :
    (primarySignedSteps is)[2 * k + 1]? = (is[k]?).map (fun j => (j, false)) := by
  induction is generalizing k with
  | nil => rfl
  | cons j is ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change ((j, true) :: (j, false) :: primarySignedSteps is)[2 * (k + 1) + 1]? = _
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]
      exact ih k

theorem primaryCompleteRowPosition_eq_signed_coordinate
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (q : PrimaryAngularStep d)
    (h : primaryRowLabel (primarySignedSteps (List.finRange d)) i = some q) :
    primaryRowPosition (primarySignedSteps (List.finRange d)).length i =
      2 * q.1.val + if q.2 then 0 else 1 := by
  let p := primaryRowPosition (primarySignedSteps (List.finRange d)).length i
  have hk : p / 2 = q.1.val := by
    have hi := primaryCompleteRowIndex_eq_coordinate i q h
    change p / 2 + 1 = q.1.val + 1 at hi
    omega
  have hlookup : (primarySignedSteps (List.finRange d))[p]? = some q := by
    rw [← primaryRowLabel_eq_getElem?]
    exact h
  have hj : (List.finRange d)[q.1.val]? = some q.1 := by
    rw [List.getElem?_eq_getElem (by simpa only [List.length_finRange] using q.1.isLt)]
    simp
  obtain hp | hp := Nat.mod_two_eq_zero_or_one p
  · have he : p = 2 * q.1.val := by omega
    rw [he, primarySignedSteps_getElem?_even, hj] at hlookup
    have hb : q.2 = true := (congrArg Prod.snd (Option.some.inj hlookup)).symm
    change p = _
    rw [hb]
    simpa using he
  · have he : p = 2 * q.1.val + 1 := by omega
    rw [he, primarySignedSteps_getElem?_odd, hj] at hlookup
    have hb : q.2 = false := (congrArg Prod.snd (Option.some.inj hlookup)).symm
    change p = _
    rw [hb]
    exact he

theorem primaryCompleteRowPrefix_eq_stepPrefix
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (q : PrimaryAngularStep d)
    (h : primaryRowLabel (primarySignedSteps (List.finRange d)) i = some q) :
    primaryRowPrefix (primarySignedSteps (List.finRange d)) i =
      primaryStepPrefix q.1 q.2 := by
  rw [primaryRowPrefix_eq_take, primaryCompleteRowPosition_eq_signed_coordinate i q h]
  have hj : (List.finRange d)[q.1.val]? = some q.1 := by
    rw [List.getElem?_eq_getElem (by simpa only [List.length_finRange] using q.1.isLt)]
    simp
  cases hb : q.2 with
  | true =>
    simp only [↓reduceIte, add_zero]
    rw [primarySignedSteps_take_even]
    simp only [primaryStepPrefix, ↓reduceIte, List.append_nil, primaryOrdinaryPrefix]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [primarySignedSteps_take_odd, hj]
    rfl

theorem primaryCompleteOutputWeight_ordinary
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (q : PrimaryAngularStep d)
    (h : primaryRowLabel (primarySignedSteps (List.finRange d)) i = some q) :
    primaryOutputWeight (primarySignedSteps (List.finRange d)) i =
      primaryOrdinaryHighWeight q.1 q.2 := by
  rw [primaryOutputWeight_ordinary _ i q h,
    primaryCompleteRowPrefix_eq_stepPrefix i q h]
  rfl

theorem primaryCompleteOutputWeight_central :
    primaryOutputWeight (primarySignedSteps (List.finRange d))
      (primaryCentralSlot (primarySignedSteps (List.finRange d)).length) =
        primaryCentralWeight d :=
  primaryOutputWeight_central _

theorem primaryCompleteRowColumns_card_le
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (q : PrimaryAngularStep d)
    (h : primaryRowLabel (primarySignedSteps (List.finRange d)) i = some q) :
    (primaryRowColumns (primarySignedSteps (List.finRange d)).length i).card ≤
      2 * (q.1.val + 1) + 1 := by
  rw [primaryRowColumns_card, ← primaryCompleteRowIndex_eq_coordinate i q h]
  exact Nat.add_le_add_right (primaryRowStage_le_twice_index _ i) 1

end HighDimensionalNeumannPolya
