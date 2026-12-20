module

public import HighDimensionalNeumannPolya.PrimaryRotationFourier
public import Mathlib.Data.List.Range

/-!
The row numbering is the order of the actual output list: two signed
steps per coordinate, followed by the central row. Hence the ordinary
row index is its position divided by two plus one. For the complete
2d-step splitting the central index is d+1.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

def primaryRowPosition : (n : ℕ) → PrimarySlots n → ℕ
  | 0, _ => 0
  | _ + 1, none => 0
  | n + 1, some i => primaryRowPosition n i + 1

def primaryCentralSlot : (n : ℕ) → PrimarySlots n
  | 0 => ()
  | n + 1 => some (primaryCentralSlot n)

def primaryRowIndex (n : ℕ) (i : PrimarySlots n) : ℕ :=
  primaryRowPosition n i / 2 + 1

theorem primaryRowPosition_le (n : ℕ) (i : PrimarySlots n) :
    primaryRowPosition n i ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases i with
    | none => exact Nat.zero_le _
    | some i => exact Nat.add_le_add_right (ih i) 1

theorem primaryRowStage_le_position (n : ℕ) (i : PrimarySlots n) :
    primaryRowStage n i ≤ primaryRowPosition n i + 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases i with
    | none => exact le_rfl
    | some i => exact Nat.add_le_add_right (ih i) 1

theorem primaryRowPosition_list (n : ℕ) :
    (primarySlotList n).map (primaryRowPosition n) = List.range (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hf : primaryRowPosition (n + 1) =
        Option.elim' 0 (fun i => primaryRowPosition n i + 1) := by
      funext i
      cases i <;> rfl
    rw [hf]
    change (none :: (primarySlotList n).map some).map
      (Option.elim' 0 (fun i => primaryRowPosition n i + 1)) = List.range (n + 1 + 1)
    rw [List.map_cons, List.map_map]
    change 0 :: (primarySlotList n).map (fun i => primaryRowPosition n i + 1) = _
    rw [show (primarySlotList n).map (fun i => primaryRowPosition n i + 1) =
        ((primarySlotList n).map (primaryRowPosition n)).map (fun k => k + 1) from
      List.map_map.symm, ih, List.range_succ_eq_map (n := n + 1)]

theorem primaryRowIndex_list (n : ℕ) :
    (primarySlotList n).map (primaryRowIndex n) =
      (List.range (n + 1)).map (fun k => k / 2 + 1) := by
  rw [← primaryRowPosition_list]
  rw [List.map_map]
  rfl

theorem primaryCentralSlot_position (n : ℕ) :
    primaryRowPosition n (primaryCentralSlot n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => change primaryRowPosition n (primaryCentralSlot n) + 1 = n + 1; rw [ih]

theorem primaryCentralSlot_stage (n : ℕ) :
    primaryRowStage n (primaryCentralSlot n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => change primaryRowStage n (primaryCentralSlot n) + 1 = n + 1; rw [ih]

theorem primaryCentralSlot_index (d : ℕ) :
    primaryRowIndex (2 * d) (primaryCentralSlot (2 * d)) = d + 1 := by
  unfold primaryRowIndex
  rw [primaryCentralSlot_position]
  omega

theorem primaryRowStage_le_twice_index (n : ℕ) (i : PrimarySlots n) :
    primaryRowStage n i ≤ 2 * primaryRowIndex n i := by
  have h := primaryRowStage_le_position n i
  unfold primaryRowIndex
  omega

theorem primaryRowIndex_le (n : ℕ) (i : PrimarySlots n) :
    primaryRowIndex n i ≤ n / 2 + 1 := by
  have h := primaryRowPosition_le n i
  unfold primaryRowIndex
  omega

theorem primarySplittingMatrix_row_card_le_twice_index
    {d : ℕ} (qs : List (PrimaryAngularStep d)) (y : Point d) (i : PrimarySlots qs.length) :
    (Finset.univ.filter (fun j => primarySplittingMatrix qs y i j ≠ 0)).card ≤
      2 * primaryRowIndex qs.length i + 1 :=
  (primarySplittingMatrix_row_support_card_le qs y i).trans
    (Nat.add_le_add_right (primaryRowStage_le_twice_index _ i) 1)

theorem primarySplittingMatrix_product_le_twice_index
    {d : ℕ} (qs : List (PrimaryAngularStep d)) (y : Point d)
    (i j : PrimarySlots qs.length) (h : primarySplittingMatrix qs y i j ≠ 0) :
    ∃ fs : List (PrimaryRotationFactor d),
      fs.length ≤ 2 * primaryRowIndex qs.length i ∧
      primarySplittingMatrix qs y i j = primaryRotationProduct fs y ∧
      ∀ f ∈ fs, (∀ u, ‖primaryRotationProfile f.2 u‖ ≤ 1) ∧
        MeasureTheory.Integrable
          (angularFourierTransform (deriv (primaryRotationComplexProfile f.2))) ∧
        primaryRotationDerivativeFourierNorm f.2 ≤ primaryRotationFourierBound := by
  obtain ⟨fs, hlen, he, hf⟩ :=
    primarySplittingMatrix_entry_product_with_fourier_bounds qs y i j h
  exact ⟨fs, hlen.trans (primaryRowStage_le_twice_index _ i), he, hf⟩

theorem primarySplittingMatrix_row_fderiv_le_twice_index
    {d : ℕ} (qs : List (PrimaryAngularStep d)) (i j : PrimarySlots qs.length) (y : Point d) :
    ‖fderiv ℝ (fun x : Point d => primarySplittingMatrix qs x i j) y‖ ≤
      (2 * primaryRowIndex qs.length i : ℕ) * (primaryRotationDerivativeBound : ℝ) := by
  apply (primarySplittingMatrix_entry_fderiv_le qs i j y).trans
  apply mul_le_mul_of_nonneg_right _ primaryRotationDerivativeBound.coe_nonneg
  exact_mod_cast primaryRowStage_le_twice_index qs.length i

theorem primarySplittingMatrix_row_sq_sum
    {d : ℕ} (qs : List (PrimaryAngularStep d)) (y : Point d) (i : PrimarySlots qs.length) :
    ∑ j, (primarySplittingMatrix qs y i j) ^ 2 = 1 := by
  have h := congrArg (fun M => M i i) (primarySplittingMatrix_orthogonal qs y)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← pow_two] using h

theorem primarySplittingMatrix_column_sq_sum
    {d : ℕ} (qs : List (PrimaryAngularStep d)) (y : Point d) (j : PrimarySlots qs.length) :
    ∑ i, (primarySplittingMatrix qs y i j) ^ 2 = 1 := by
  have h := congrArg (fun M => M j j) (primarySplittingMatrix_orthogonal_reverse qs y)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← pow_two] using h

theorem primaryCompleteSplitting_central_index (d : ℕ) :
    let qs := primarySignedSteps (List.finRange d)
    primaryRowIndex qs.length (primaryCentralSlot qs.length) = d + 1 := by
  dsimp only
  unfold primaryRowIndex
  rw [primaryCentralSlot_position, primarySignedSteps_length, List.length_finRange]
  omega

theorem primaryCompleteSplitting_row_index_le {d : ℕ}
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length) :
    primaryRowIndex (primarySignedSteps (List.finRange d)).length i ≤ d + 1 := by
  have h := primaryRowIndex_le (primarySignedSteps (List.finRange d)).length i
  have hl := primarySignedSteps_length (List.finRange d)
  rw [List.length_finRange] at hl
  omega

theorem primarySplittingMatrix_entry_global_product_with_fourier_bounds
    {d : ℕ} (qs : List (PrimaryAngularStep d)) (i j : PrimarySlots qs.length) :
    (∀ y : Point d, primarySplittingMatrix qs y i j = 0) ∨
      ∃ fs : List (PrimaryRotationFactor d),
        fs.length ≤ 2 * primaryRowIndex qs.length i ∧
        (∀ y : Point d, primarySplittingMatrix qs y i j = primaryRotationProduct fs y) ∧
        ∀ f ∈ fs, (∀ u, ‖primaryRotationProfile f.2 u‖ ≤ 1) ∧
          MeasureTheory.Integrable
            (angularFourierTransform (deriv (primaryRotationComplexProfile f.2))) ∧
          primaryRotationDerivativeFourierNorm f.2 ≤ primaryRotationFourierBound := by
  rcases primarySplittingMatrix_entry_zero_or_product qs i j with hz | ⟨fs, hlen, he⟩
  · exact Or.inl hz
  · right
    refine ⟨fs, hlen.trans (primaryRowStage_le_twice_index _ i), he, ?_⟩
    intro f _
    exact ⟨primaryRotationProfile_norm_le f.2,
      primaryRotationDerivative_angularFourier_integrable f.2,
      primaryRotationDerivativeFourierNorm_le f.2⟩

end HighDimensionalNeumannPolya
