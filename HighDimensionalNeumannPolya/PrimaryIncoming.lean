module

public import HighDimensionalNeumannPolya.PrimaryRowLabels
public import HighDimensionalNeumannPolya.PrimaryAngularSupport

/-! Reindex the inputs by output slots. The central index denotes
the original input and each signed index its own auxiliary input. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def inputShift : (n : ℕ) → Equiv.Perm (PrimarySlots n)
  | 0 => Equiv.refl _
  | n+1 => (Equiv.optionCongr (inputShift n)).trans
      (Equiv.swap none (some (primaryCurrentSlot n)))

theorem inputShift_central (n : ℕ) :
    inputShift n (primaryCentralSlot n) = primaryCurrentSlot n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Equiv.swap none (some (primaryCurrentSlot n))
      (some (inputShift n (primaryCentralSlot n))) = none
    rw [ih,Equiv.swap_apply_right]

def incomingWeight (qs : List (PrimaryAngularStep d)) (i : PrimarySlots qs.length) :
    Point d → ℝ :=
  match primaryRowLabel qs i with
  | none => fun _ => 1
  | some q => primaryAuxiliaryWeight (primaryRowPrefix qs i) q

theorem incoming_central (qs : List (PrimaryAngularStep d)) :
    incomingWeight qs (primaryCentralSlot qs.length) = fun _ => 1 := by
  simp [incomingWeight,primaryRowLabel_central]

theorem incoming_ordinary (qs : List (PrimaryAngularStep d)) (i : PrimarySlots qs.length)
    {q : PrimaryAngularStep d} (h : primaryRowLabel qs i = some q) :
    incomingWeight qs i = primaryAuxiliaryWeight (primaryRowPrefix qs i) q := by
  simp [incomingWeight,h]

theorem incoming_eq (qs : List (PrimaryAngularStep d)) (i : PrimarySlots qs.length)
    (y : Point d) (v : ℝ) :
    primaryInputVector qs y v (inputShift qs.length i) = v * incomingWeight qs i y := by
  induction qs generalizing v with
  | nil => cases i; exact (mul_one _).symm
  | cons q qs ih =>
    by_cases hc : i = primaryCentralSlot (q::qs).length
    · rw [hc,inputShift_central,primaryInputVector_current,incoming_central,mul_one]
    cases i with
    | none =>
      have he : inputShift (qs.length+1) none = some (primaryCurrentSlot qs.length) :=
        Equiv.swap_apply_left none (some (primaryCurrentSlot qs.length))
      change primaryInputVector (q::qs) y v (inputShift (qs.length+1) none) = _
      rw [he]
      change (if primaryCurrentSlot qs.length = primaryCurrentSlot qs.length then
        v * primaryAngularRise (signedPrimaryCoordinate q y) *
          primaryAngularFall (signedPrimaryCoordinate q y) else _) = _
      simp [incomingWeight,primaryRowLabel,primaryRowPrefix,primaryAuxiliaryWeight,
        primaryHighWeight,primaryLowPrefix,mul_assoc]
    | some i =>
      have hi : i ≠ primaryCentralSlot qs.length := fun h => hc (congrArg some h)
      have hne : inputShift qs.length i ≠ primaryCurrentSlot qs.length :=
        fun h => hi ((inputShift _).injective (h.trans (inputShift_central _).symm))
      have he : inputShift (qs.length+1) (some i) = some (inputShift qs.length i) :=
        Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _)
          (fun h => hne (Option.some.inj h))
      obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp
        (mt (primaryRowLabel_none_iff qs i).mp hi)
      change primaryInputVector (q::qs) y v (inputShift (qs.length+1) (some i)) = _
      rw [he]
      change (if inputShift qs.length i = primaryCurrentSlot qs.length then _ else
        primaryInputVector qs y (v * primaryAngularFall (signedPrimaryCoordinate q y))
          (inputShift qs.length i)) = _
      rw [ite_eq_right hne,ih]
      simp only [incomingWeight,primaryRowLabel,primaryRowPrefix,hr,primaryAuxiliaryWeight,
        primaryHighWeight,primaryLowPrefix]
      ring

end HighDimensionalNeumannPolya
