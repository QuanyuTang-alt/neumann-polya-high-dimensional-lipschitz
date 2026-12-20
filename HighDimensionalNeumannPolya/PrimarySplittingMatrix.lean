module

public import HighDimensionalNeumannPolya.PrimaryCornerConjugation

/-!
The full smooth orthogonal matrix of the sequential primary splitting.
Coordinates are indexed recursively: the current coordinate comes
first, and each step introduces a fresh auxiliary coordinate. The
matrix is independent of the initial scalar and conjugates its entire
input diagonal to the high outputs and final central output.
-/

@[expose] public noncomputable section

open scoped Matrix

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def PrimarySlots : ℕ → Type
  | 0 => Unit
  | n + 1 => Option (PrimarySlots n)

instance primarySlotsFintype (n : ℕ) : Fintype (PrimarySlots n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Option (PrimarySlots n)))

instance primarySlotsDecidableEq (n : ℕ) : DecidableEq (PrimarySlots n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (Option (PrimarySlots n)))

def primaryCurrentSlot : (n : ℕ) → PrimarySlots n
  | 0 => ()
  | _ + 1 => none

theorem primarySlots_card (n : ℕ) : Fintype.card (PrimarySlots n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Option (PrimarySlots n)) = _
    rw [Fintype.card_option, ih]

def primaryInputVector : (qs : List (PrimaryAngularStep d)) →
    Point d → ℝ → PrimarySlots qs.length → ℝ
  | [], _, v => fun _ => v
  | q :: qs, y, v => primaryCornerInput (signedPrimaryCoordinate q y) v
      (primaryCurrentSlot qs.length)
        (primaryInputVector qs y (v * primaryAngularFall (signedPrimaryCoordinate q y)))

def primaryOutputVector : (qs : List (PrimaryAngularStep d)) →
    Point d → ℝ → PrimarySlots qs.length → ℝ
  | [], _, v => fun _ => v
  | q :: qs, y, v => Option.elim' (v * primaryAngularRise (signedPrimaryCoordinate q y))
      (primaryOutputVector qs y (v * primaryAngularFall (signedPrimaryCoordinate q y)))

theorem primaryInputVector_current (qs : List (PrimaryAngularStep d))
    (y : Point d) (v : ℝ) :
    primaryInputVector qs y v (primaryCurrentSlot qs.length) = v := by
  cases qs <;> rfl

def primarySplittingMatrix : (qs : List (PrimaryAngularStep d)) → Point d →
    Matrix (PrimarySlots qs.length) (PrimarySlots qs.length) ℝ
  | [], _ => 1
  | q :: qs, y => primaryMatrixPad 1 (primarySplittingMatrix qs y) *
      primaryAngularCorner (signedPrimaryCoordinate q y) (primaryCurrentSlot qs.length)

theorem primarySplittingMatrix_orthogonal (qs : List (PrimaryAngularStep d)) (y : Point d) :
    primarySplittingMatrix qs y * (primarySplittingMatrix qs y).transpose = 1 := by
  induction qs with
  | nil => simp only [primarySplittingMatrix, Matrix.transpose_one, one_mul]
  | cons q qs ih =>
    let A := primaryMatrixPad 1 (primarySplittingMatrix qs y)
    let G := primaryAngularCorner (signedPrimaryCoordinate q y) (primaryCurrentSlot qs.length)
    change (A * G) * (A * G).transpose = 1
    rw [Matrix.transpose_mul]
    calc
      (A * G) * (G.transpose * A.transpose) = A * (G * G.transpose) * A.transpose := by
        simp only [mul_assoc]
      _ = A * A.transpose := by rw [primaryAngularCorner_orthogonal]; simp only [mul_one]
      _ = 1 := by
        change primaryMatrixPad 1 _ * (primaryMatrixPad 1 _).transpose = _
        rw [primaryMatrixPad_transpose, primaryMatrixPad_mul, ih, one_mul,
          primaryMatrixPad_one]

theorem primarySplittingMatrix_orthogonal_reverse
    (qs : List (PrimaryAngularStep d)) (y : Point d) :
    (primarySplittingMatrix qs y).transpose * primarySplittingMatrix qs y = 1 := by
  induction qs with
  | nil => simp only [primarySplittingMatrix, Matrix.transpose_one, one_mul]
  | cons q qs ih =>
    let A := primaryMatrixPad 1 (primarySplittingMatrix qs y)
    let G := primaryAngularCorner (signedPrimaryCoordinate q y) (primaryCurrentSlot qs.length)
    have hA : A.transpose * A = 1 := by
      rw [primaryMatrixPad_transpose, primaryMatrixPad_mul, ih, one_mul, primaryMatrixPad_one]
    change (A * G).transpose * (A * G) = 1
    rw [Matrix.transpose_mul]
    calc
      (G.transpose * A.transpose) * (A * G) = G.transpose * (A.transpose * A) * G := by
        simp only [mul_assoc]
      _ = G.transpose * G := by rw [hA]; simp only [mul_one]
      _ = 1 := primaryAngularCorner_orthogonal_reverse _ _

theorem primarySplittingMatrix_conjugates (qs : List (PrimaryAngularStep d))
    (y : Point d) (v : ℝ) :
    primarySplittingMatrix qs y * Matrix.diagonal (primaryInputVector qs y v) *
        (primarySplittingMatrix qs y).transpose =
      Matrix.diagonal (primaryOutputVector qs y v) := by
  induction qs generalizing v with
  | nil => simp only [primarySplittingMatrix, Matrix.transpose_one, one_mul, mul_one,
      primaryInputVector, primaryOutputVector]
  | cons q qs ih =>
    let u := signedPrimaryCoordinate q y
    let low := v * primaryAngularFall u
    let A := primaryMatrixPad 1 (primarySplittingMatrix qs y)
    let G := primaryAngularCorner u (primaryCurrentSlot qs.length)
    have he : primaryCornerOutput u v (primaryCurrentSlot qs.length)
        (primaryInputVector qs y low) =
        Option.elim' (v * primaryAngularRise u) (primaryInputVector qs y low) := by
      funext i
      cases i with
      | none => rfl
      | some i =>
        change (if i = primaryCurrentSlot qs.length then low else
          primaryInputVector qs y low i) = primaryInputVector qs y low i
        by_cases hi : i = primaryCurrentSlot qs.length
        · rw [hi, ite_eq_left rfl, primaryInputVector_current]
        · rw [ite_eq_right hi]
    change (A * G) * Matrix.diagonal
      (primaryCornerInput u v (primaryCurrentSlot qs.length) (primaryInputVector qs y low)) *
        (A * G).transpose = _
    rw [Matrix.transpose_mul]
    calc
      _ = A * (G * Matrix.diagonal
          (primaryCornerInput u v (primaryCurrentSlot qs.length) (primaryInputVector qs y low)) *
            G.transpose) * A.transpose := by simp only [mul_assoc]
      _ = A * Matrix.diagonal
          (Option.elim' (v * primaryAngularRise u) (primaryInputVector qs y low)) *
            A.transpose := by rw [primaryAngularCorner_conjugates, he]
      _ = Matrix.diagonal
          (Option.elim' (v * primaryAngularRise u) (primaryOutputVector qs y low)) :=
        primaryMatrixPad_conjugates _ _ _ (ih low) _
      _ = _ := rfl

theorem primarySplittingMatrix_entry_contDiff (qs : List (PrimaryAngularStep d))
    (i j : PrimarySlots qs.length) {n : ℕ∞} :
    ContDiff ℝ n (fun y : Point d => primarySplittingMatrix qs y i j) := by
  induction qs with
  | nil => exact contDiff_const
  | cons q qs ih =>
    change ContDiff ℝ n (fun y : Point d =>
      ∑ k, primaryMatrixPad 1 (primarySplittingMatrix qs y) i k *
        primaryAngularCorner (signedPrimaryCoordinate q y) (primaryCurrentSlot qs.length) k j)
    apply ContDiff.sum
    intro k _
    exact (primaryMatrixPad_entry_contDiff ih 1 i k).mul
      ((primaryAngularCorner_entry_contDiff _ k j).comp (signedPrimaryCoordinate_contDiff q))

end HighDimensionalNeumannPolya
