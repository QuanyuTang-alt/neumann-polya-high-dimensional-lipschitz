module

public import HighDimensionalNeumannPolya.PrimaryAngularWeights

/-!
The actual primary weights satisfy the ordinary and central support
conditions. Processing both signs of a coordinate restricts every
subsequent low prefix to the manuscript's coordinate band.
-/

@[expose] public noncomputable section

open Set
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem primaryLowPrefix_zero_of_mem (qs : List (PrimaryAngularStep d))
    {q : PrimaryAngularStep d} (hq : q ∈ qs) (y : Point d)
    (hy : 1 / 6 ≤ signedPrimaryCoordinate q y) :
    primaryLowPrefix qs y = 0 := by
  induction qs with
  | nil => exact False.elim (List.not_mem_nil hq)
  | cons a qs ih =>
    obtain h | h := List.mem_cons.mp hq
    · subst a
      rw [primaryLowPrefix, primaryAngularFall_zero hy, zero_mul]
    · rw [primaryLowPrefix, ih h, mul_zero]

theorem primaryLowPrefix_bandSupported (qs : List (PrimaryAngularStep d))
    (s : Finset (Fin d))
    (hs : ∀ i ∈ s, (i, true) ∈ qs ∧ (i, false) ∈ qs) :
    PhysicalBandSupported s (primaryLowPrefix qs) := by
  intro y hy
  simp only [coordinateBand, mem_ofPred_eq, not_forall, not_le] at hy
  obtain ⟨i, hi, hiy⟩ := hy
  by_cases hp : 0 ≤ y i
  · rw [abs_of_nonneg hp] at hiy
    apply primaryLowPrefix_zero_of_mem qs (hs i hi).1 y
    change 1 / 6 ≤ if true then y i else -y i
    simp only [↓reduceIte]
    linarith only [hiy]
  · rw [abs_of_neg (lt_of_not_ge hp)] at hiy
    apply primaryLowPrefix_zero_of_mem qs (hs i hi).2 y
    change 1 / 6 ≤ if false then y i else -y i
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith only [hiy]

theorem primaryHighWeight_bandSupported (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) (s : Finset (Fin d))
    (hs : ∀ i ∈ s, (i, true) ∈ qs ∧ (i, false) ∈ qs) :
    PhysicalBandSupported s (primaryHighWeight qs q) :=
  (primaryLowPrefix_bandSupported qs s hs).mul_right _

theorem primaryAuxiliaryWeight_bandSupported (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) (s : Finset (Fin d))
    (hs : ∀ i ∈ s, (i, true) ∈ qs ∧ (i, false) ∈ qs) :
    PhysicalBandSupported s (primaryAuxiliaryWeight qs q) :=
  (primaryHighWeight_bandSupported qs q s hs).mul_right _

theorem primaryHighWeight_zero_low (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) (y : Point d)
    (hy : signedPrimaryCoordinate q y ≤ 1 / 16) :
    primaryHighWeight qs q y = 0 := by
  rw [primaryHighWeight, primaryAngularRise_zero hy, mul_zero]

theorem primaryAuxiliaryWeight_zero_low (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) (y : Point d)
    (hy : signedPrimaryCoordinate q y ≤ 1 / 16) :
    primaryAuxiliaryWeight qs q y = 0 := by
  rw [primaryAuxiliaryWeight, primaryHighWeight_zero_low qs q y hy, zero_mul]

theorem primaryHighWeight_active (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) (y : Point d) (hy : primaryHighWeight qs q y ≠ 0) :
    1 / 25 ≤ signedPrimaryCoordinate q y := by
  have h : ¬signedPrimaryCoordinate q y ≤ 1 / 16 :=
    fun h => hy (primaryHighWeight_zero_low qs q y h)
  linarith only [h]

theorem primaryAuxiliaryWeight_active (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) (y : Point d) (hy : primaryAuxiliaryWeight qs q y ≠ 0) :
    1 / 25 ≤ signedPrimaryCoordinate q y := by
  have h : ¬signedPrimaryCoordinate q y ≤ 1 / 16 :=
    fun h => hy (primaryAuxiliaryWeight_zero_low qs q y h)
  linarith only [h]

def primarySignedSteps (is : List (Fin d)) : List (PrimaryAngularStep d) :=
  is.flatMap (fun i => [(i, true), (i, false)])

theorem mem_primarySignedSteps {is : List (Fin d)} {i : Fin d}
    (hi : i ∈ is) (b : Bool) : (i, b) ∈ primarySignedSteps is := by
  apply List.mem_flatMap.mpr
  refine ⟨i, hi, ?_⟩
  cases b <;> simp

theorem primarySignedSteps_length (is : List (Fin d)) :
    (primarySignedSteps is).length = 2 * is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change ([(i, true), (i, false)] ++ primarySignedSteps is).length = _
    rw [List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

def primaryOrdinaryPrefix (j : Fin d) : List (PrimaryAngularStep d) :=
  primarySignedSteps (List.finRange d |>.take j.val)

def primaryCentralWeight (d : ℕ) : Point d → ℝ :=
  primaryLowPrefix (primarySignedSteps (List.finRange d))

theorem primaryOrdinaryPrefix_contains (j i : Fin d) (hi : i < j) (b : Bool) :
    (i, b) ∈ primaryOrdinaryPrefix j := by
  apply mem_primarySignedSteps
  apply List.mem_take_iff_getElem.mpr
  refine ⟨i.val, ?_, ?_⟩
  · simp only [List.length_finRange]
    exact lt_min hi i.isLt
  · simp

theorem primaryOrdinaryPrefix_length (j : Fin d) :
    (primaryOrdinaryPrefix j).length = 2 * j.val := by
  rw [primaryOrdinaryPrefix, primarySignedSteps_length, List.length_take,
    List.length_finRange, Nat.min_eq_left j.isLt.le]

def primaryStepPrefix (j : Fin d) (b : Bool) : List (PrimaryAngularStep d) :=
  primaryOrdinaryPrefix j ++ if b then [] else [(j, true)]

theorem primaryStepPrefix_contains (j i : Fin d) (hi : i < j) (b s : Bool) :
    (i, s) ∈ primaryStepPrefix j b :=
  List.mem_append_left _ (primaryOrdinaryPrefix_contains j i hi s)

theorem primaryStepPrefix_length (j : Fin d) (b : Bool) :
    (primaryStepPrefix j b).length = 2 * j.val + if b then 0 else 1 := by
  rw [primaryStepPrefix, List.length_append, primaryOrdinaryPrefix_length]
  cases b <;> simp

def primaryOrdinaryHighWeight (j : Fin d) (b : Bool) : Point d → ℝ :=
  primaryHighWeight (primaryStepPrefix j b) (j, b)

def primaryOrdinaryAuxiliaryWeight (j : Fin d) (b : Bool) : Point d → ℝ :=
  primaryAuxiliaryWeight (primaryStepPrefix j b) (j, b)

theorem primaryOrdinaryHigh_band (j : Fin d) (b : Bool) :
    PhysicalBandSupported (Finset.univ.filter (fun i : Fin d => i < j))
      (primaryHighWeight (primaryOrdinaryPrefix j) (j, b)) := by
  apply primaryHighWeight_bandSupported
  intro i hi
  exact ⟨primaryOrdinaryPrefix_contains j i (Finset.mem_filter.mp hi).2 true,
    primaryOrdinaryPrefix_contains j i (Finset.mem_filter.mp hi).2 false⟩

theorem primaryOrdinaryAuxiliary_band (j : Fin d) (b : Bool) :
    PhysicalBandSupported (Finset.univ.filter (fun i : Fin d => i < j))
      (primaryAuxiliaryWeight (primaryOrdinaryPrefix j) (j, b)) := by
  apply primaryAuxiliaryWeight_bandSupported
  intro i hi
  exact ⟨primaryOrdinaryPrefix_contains j i (Finset.mem_filter.mp hi).2 true,
    primaryOrdinaryPrefix_contains j i (Finset.mem_filter.mp hi).2 false⟩

theorem actualPrimaryOrdinaryHigh_band (j : Fin d) (b : Bool) :
    PhysicalBandSupported (Finset.univ.filter (fun i : Fin d => i < j))
      (primaryOrdinaryHighWeight j b) := by
  apply primaryHighWeight_bandSupported
  intro i hi
  exact ⟨primaryStepPrefix_contains j i (Finset.mem_filter.mp hi).2 b true,
    primaryStepPrefix_contains j i (Finset.mem_filter.mp hi).2 b false⟩

theorem actualPrimaryOrdinaryAuxiliary_band (j : Fin d) (b : Bool) :
    PhysicalBandSupported (Finset.univ.filter (fun i : Fin d => i < j))
      (primaryOrdinaryAuxiliaryWeight j b) := by
  apply primaryAuxiliaryWeight_bandSupported
  intro i hi
  exact ⟨primaryStepPrefix_contains j i (Finset.mem_filter.mp hi).2 b true,
    primaryStepPrefix_contains j i (Finset.mem_filter.mp hi).2 b false⟩

theorem actualPrimaryOrdinaryHigh_active (j : Fin d) (b : Bool) (y : Point d)
    (hy : primaryOrdinaryHighWeight j b y ≠ 0) :
    1 / 25 ≤ signedPrimaryCoordinate (j, b) y :=
  primaryHighWeight_active _ _ _ hy

theorem actualPrimaryOrdinaryAuxiliary_active (j : Fin d) (b : Bool) (y : Point d)
    (hy : primaryOrdinaryAuxiliaryWeight j b y ≠ 0) :
    1 / 25 ≤ signedPrimaryCoordinate (j, b) y :=
  primaryAuxiliaryWeight_active _ _ _ hy

theorem primaryCentralWeight_band :
    PhysicalBandSupported (Finset.univ : Finset (Fin d)) (primaryCentralWeight d) := by
  apply primaryLowPrefix_bandSupported
  intro i _
  exact ⟨mem_primarySignedSteps (List.mem_finRange i) true,
    mem_primarySignedSteps (List.mem_finRange i) false⟩

theorem primaryCentralWeight_contDiff {n : ℕ∞} :
    ContDiff ℝ n (primaryCentralWeight d) := by
  unfold primaryCentralWeight
  exact primaryLowPrefix_contDiff _

theorem primaryCentralWeight_norm_le (y : Point d) :
    ‖primaryCentralWeight d y‖ ≤ 1 := by
  unfold primaryCentralWeight
  exact primaryLowPrefix_norm_le _ y

theorem primaryCentralWeight_fderiv_le (y : Point d) :
    ‖fderiv ℝ (primaryCentralWeight d) y‖ ≤
      ((primarySignedSteps (List.finRange d)).length : ℝ) *
        (primaryAngularDerivativeBound : ℝ) := by
  unfold primaryCentralWeight
  exact primaryLowPrefix_fderiv_le _ y

def primaryHighSourceFactor (ε : ℝ≥0) (t : ℝ)
    (qs : List (PrimaryAngularStep d)) (q : PrimaryAngularStep d) :
    ComplexSourceFactor ε t d :=
  physicalAngularFactor ε t (primaryHighWeight qs q)
    (by positivity : 0 ≤ ((qs.length : ℝ) + 1) * (primaryAngularDerivativeBound : ℝ))
    (primaryHighWeight_contDiff qs q)
    (fun y => by simpa only [← Real.norm_eq_abs] using primaryHighWeight_norm_le qs q y)
    (primaryHighWeight_fderiv_le qs q)

def primaryAuxiliarySourceFactor (ε : ℝ≥0) (t : ℝ)
    (qs : List (PrimaryAngularStep d)) (q : PrimaryAngularStep d) :
    ComplexSourceFactor ε t d :=
  physicalAngularFactor ε t (primaryAuxiliaryWeight qs q)
    (by positivity : 0 ≤ ((qs.length : ℝ) + 2) * (primaryAngularDerivativeBound : ℝ))
    (primaryAuxiliaryWeight_contDiff qs q)
    (fun y => by simpa only [← Real.norm_eq_abs] using primaryAuxiliaryWeight_norm_le qs q y)
    (primaryAuxiliaryWeight_fderiv_le qs q)

def primaryCentralSourceFactor (ε : ℝ≥0) (t : ℝ) (d : ℕ) :
    ComplexSourceFactor ε t d :=
  physicalAngularFactor ε t (primaryCentralWeight d)
    (by positivity : 0 ≤ ((primarySignedSteps (List.finRange d)).length : ℝ) *
      (primaryAngularDerivativeBound : ℝ))
    primaryCentralWeight_contDiff
    (fun y => by simpa only [← Real.norm_eq_abs] using primaryCentralWeight_norm_le y)
    primaryCentralWeight_fderiv_le

end HighDimensionalNeumannPolya
