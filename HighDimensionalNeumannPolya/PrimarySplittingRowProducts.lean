module

public import HighDimensionalNeumannPolya.PrimaryRotationFactors

/-!
Each actual nonzero matrix entry is a product of literal signed
one-variable rotation factors. There is no sum of products in this
representation, and the number of factors is bounded by its row stage.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def primarySplittingRowFactors : (qs : List (PrimaryAngularStep d)) →
    PrimarySlots qs.length → PrimarySlots qs.length → Option (List (PrimaryRotationFactor d))
  | [], _, _ => some []
  | q :: _, none, none => some [(q, .cosine)]
  | q :: qs, none, some j =>
      if j = primaryCurrentSlot qs.length then some [(q, .sine)] else none
  | q :: qs, some i, none =>
      (primarySplittingRowFactors qs i (primaryCurrentSlot qs.length)).map
        (fun fs => (q, .negativeSine) :: fs)
  | q :: qs, some i, some j =>
      if j = primaryCurrentSlot qs.length then
        (primarySplittingRowFactors qs i j).map (fun fs => (q, .cosine) :: fs)
      else primarySplittingRowFactors qs i j

theorem primarySplittingRowFactors_length_le (qs : List (PrimaryAngularStep d))
    (i j : PrimarySlots qs.length) (fs : List (PrimaryRotationFactor d))
    (h : primarySplittingRowFactors qs i j = some fs) :
    fs.length ≤ primaryRowStage qs.length i := by
  induction qs generalizing fs with
  | nil =>
    simp only [primarySplittingRowFactors, Option.some.injEq] at h
    subst fs
    exact le_rfl
  | cons q qs ih =>
    cases i with
    | none =>
      cases j with
      | none =>
        simp only [primarySplittingRowFactors, Option.some.injEq] at h
        subst fs
        exact le_rfl
      | some j =>
        by_cases hj : j = primaryCurrentSlot qs.length
        · simp only [primarySplittingRowFactors, hj, ↓reduceIte, Option.some.injEq] at h
          subst fs
          exact le_rfl
        · simp only [primarySplittingRowFactors, hj, ↓reduceIte] at h
          cases h
    | some i =>
      cases j with
      | none =>
        cases he : primarySplittingRowFactors qs i (primaryCurrentSlot qs.length) with
        | none =>
          simp only [primarySplittingRowFactors, he, Option.map_none] at h
          cases h
        | some gs =>
          simp only [primarySplittingRowFactors, he, Option.map_some, Option.some.injEq] at h
          subst fs
          exact Nat.add_le_add_right (ih i _ gs he) 1
      | some j =>
        by_cases hj : j = primaryCurrentSlot qs.length
        · subst j
          cases he : primarySplittingRowFactors qs i (primaryCurrentSlot qs.length) with
          | none =>
            simp only [primarySplittingRowFactors, ↓reduceIte, he, Option.map_none] at h
            cases h
          | some gs =>
            simp only [primarySplittingRowFactors, ↓reduceIte, he,
              Option.map_some, Option.some.injEq] at h
            subst fs
            exact Nat.add_le_add_right (ih i _ gs he) 1
        · simp only [primarySplittingRowFactors, hj, ↓reduceIte] at h
          exact (ih i j fs h).trans (Nat.le_succ _)

theorem primarySplittingMatrix_entry_eq_product (qs : List (PrimaryAngularStep d))
    (y : Point d) (i j : PrimarySlots qs.length) :
    primarySplittingMatrix qs y i j =
      (primarySplittingRowFactors qs i j).elim 0 (fun fs => primaryRotationProduct fs y) := by
  induction qs with
  | nil =>
    cases i
    cases j
    rfl
  | cons q qs ih =>
    cases i with
    | none =>
      cases j with
      | none =>
        rw [primarySplittingMatrix, primaryAngularCorner, primaryMatrixPad_corner_none_none]
        simp only [primarySplittingRowFactors, Option.elim_some,
          primaryRotationProduct_cons, primaryRotationProduct_nil, mul_one]
        rfl
      | some j =>
        rw [primarySplittingMatrix, primaryAngularCorner, primaryMatrixPad_corner_none_some]
        by_cases hj : j = primaryCurrentSlot qs.length <;>
          simp only [primarySplittingRowFactors, hj, ↓reduceIte,
            Option.elim_some, Option.elim_none]
        rw [primaryRotationProduct_cons, primaryRotationProduct_nil, mul_one]
        rfl
    | some i =>
      cases j with
      | none =>
        rw [primarySplittingMatrix, primaryAngularCorner, primaryMatrixPad_corner_some_none,
          ih i (primaryCurrentSlot qs.length)]
        cases he : primarySplittingRowFactors qs i (primaryCurrentSlot qs.length) <;>
          simp only [primarySplittingRowFactors, he, Option.map_none, Option.map_some,
            Option.elim_none, Option.elim_some, mul_zero]
        rfl
      | some j =>
        rw [primarySplittingMatrix, primaryAngularCorner, primaryMatrixPad_corner_some_some]
        by_cases hj : j = primaryCurrentSlot qs.length
        · subst j
          rw [ite_eq_left rfl, ih i (primaryCurrentSlot qs.length)]
          cases he : primarySplittingRowFactors qs i (primaryCurrentSlot qs.length) <;>
            simp only [primarySplittingRowFactors, ↓reduceIte, he,
              Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, mul_zero]
          rfl
        · rw [ite_eq_right hj, ih i j]
          simp only [primarySplittingRowFactors, hj, ↓reduceIte]

theorem primarySplittingMatrix_entry_product_of_ne_zero
    (qs : List (PrimaryAngularStep d)) (y : Point d) (i j : PrimarySlots qs.length)
    (h : primarySplittingMatrix qs y i j ≠ 0) :
    ∃ fs : List (PrimaryRotationFactor d),
      fs.length ≤ primaryRowStage qs.length i ∧
      primarySplittingMatrix qs y i j = primaryRotationProduct fs y := by
  cases he : primarySplittingRowFactors qs i j with
  | none =>
    exact False.elim (h (by rw [primarySplittingMatrix_entry_eq_product, he]; rfl))
  | some fs =>
    exact ⟨fs, primarySplittingRowFactors_length_le qs i j fs he,
      by rw [primarySplittingMatrix_entry_eq_product, he]; rfl⟩

theorem primarySplittingMatrix_entry_zero_or_product
    (qs : List (PrimaryAngularStep d)) (i j : PrimarySlots qs.length) :
    (∀ y : Point d, primarySplittingMatrix qs y i j = 0) ∨
      ∃ fs : List (PrimaryRotationFactor d),
        fs.length ≤ primaryRowStage qs.length i ∧
        ∀ y : Point d, primarySplittingMatrix qs y i j = primaryRotationProduct fs y := by
  cases he : primarySplittingRowFactors qs i j with
  | none =>
    left
    intro y
    rw [primarySplittingMatrix_entry_eq_product, he]
    rfl
  | some fs =>
    right
    refine ⟨fs, primarySplittingRowFactors_length_le qs i j fs he, ?_⟩
    intro y
    rw [primarySplittingMatrix_entry_eq_product, he]
    rfl

theorem primarySplittingMatrix_entry_norm_le (qs : List (PrimaryAngularStep d))
    (y : Point d) (i j : PrimarySlots qs.length) :
    ‖primarySplittingMatrix qs y i j‖ ≤ 1 := by
  rw [primarySplittingMatrix_entry_eq_product]
  cases primarySplittingRowFactors qs i j with
  | none => change ‖(0 : ℝ)‖ ≤ 1; norm_num
  | some fs => exact primaryRotationProduct_norm_le fs y

theorem primarySplittingMatrix_entry_lipschitz
    (qs : List (PrimaryAngularStep d)) (i j : PrimarySlots qs.length) :
    LipschitzWith ((primaryRowStage qs.length i : ℝ≥0) * primaryRotationDerivativeBound)
      (fun y : Point d => primarySplittingMatrix qs y i j) := by
  have he := primarySplittingMatrix_entry_eq_product qs
  cases hf : primarySplittingRowFactors qs i j with
  | none =>
    have hz : (fun y : Point d => primarySplittingMatrix qs y i j) = fun _ => 0 := by
      funext y
      rw [he y, hf]
      rfl
    rw [hz]
    exact (LipschitzWith.const (0 : ℝ)).weaken (by positivity)
  | some fs =>
    have hp : (fun y : Point d => primarySplittingMatrix qs y i j) =
        primaryRotationProduct fs := by
      funext y
      rw [he y, hf]
      rfl
    rw [hp]
    apply (primaryRotationProduct_lipschitz fs).weaken
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast primarySplittingRowFactors_length_le qs i j fs hf

theorem primarySplittingMatrix_entry_fderiv_le
    (qs : List (PrimaryAngularStep d)) (i j : PrimarySlots qs.length) (y : Point d) :
    ‖fderiv ℝ (fun x : Point d => primarySplittingMatrix qs x i j) y‖ ≤
      (primaryRowStage qs.length i : ℝ) * (primaryRotationDerivativeBound : ℝ) :=
  norm_fderiv_le_of_lipschitz ℝ (primarySplittingMatrix_entry_lipschitz qs i j)

end HighDimensionalNeumannPolya
