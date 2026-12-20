module

public import HighDimensionalNeumannPolya.PrimaryAngularRotation

/-!
The complete classical input and output lists of the sequential primary
splitting have the same multiset. This is proved for every finite signed
coordinate sequence and every initial scalar, before any averaging.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem primaryAngular_disjoint (u : ℝ) :
    primaryAngularRise u = 1 ∨ primaryAngularFall u = 1 := by
  by_cases h : 1 / 12 ≤ u
  · exact Or.inl (primaryAngularRise_one h)
  · exact Or.inr (primaryAngularFall_one (by linarith only [h]))

theorem primaryAngular_scalar_pair (u v : ℝ) :
    List.Perm [v, v * primaryAngularRise u * primaryAngularFall u]
      [v * primaryAngularRise u, v * primaryAngularFall u] := by
  obtain h | h := primaryAngular_disjoint u
  · rw [h, mul_one]
  · rw [h, mul_one]
    simp only [mul_one]
    exact List.Perm.swap _ _ _

def primaryInputValues : List (PrimaryAngularStep d) → Point d → ℝ → List ℝ
  | [], _, v => [v]
  | q :: qs, y, v =>
      v :: (v * primaryAngularRise (signedPrimaryCoordinate q y) *
        primaryAngularFall (signedPrimaryCoordinate q y)) ::
          (primaryInputValues qs y (v * primaryAngularFall (signedPrimaryCoordinate q y))).tail

def primaryOutputValues : List (PrimaryAngularStep d) → Point d → ℝ → List ℝ
  | [], _, v => [v]
  | q :: qs, y, v =>
      (v * primaryAngularRise (signedPrimaryCoordinate q y)) ::
        primaryOutputValues qs y (v * primaryAngularFall (signedPrimaryCoordinate q y))

theorem primaryInputValues_head (qs : List (PrimaryAngularStep d))
    (y : Point d) (v : ℝ) :
    primaryInputValues qs y v = v :: (primaryInputValues qs y v).tail := by
  cases qs <;> rfl

theorem primaryInputValues_perm_output (qs : List (PrimaryAngularStep d))
    (y : Point d) (v : ℝ) :
    (primaryInputValues qs y v).Perm (primaryOutputValues qs y v) := by
  induction qs generalizing v with
  | nil => exact List.Perm.refl _
  | cons q qs ih =>
    let u := signedPrimaryCoordinate q y
    let low := v * primaryAngularFall u
    have hpair := (primaryAngular_scalar_pair u v).append_right
      (primaryInputValues qs y low).tail
    have htail : (low :: (primaryInputValues qs y low).tail).Perm
        (primaryOutputValues qs y low) := by
      rw [← primaryInputValues_head qs y low]
      exact ih low
    exact hpair.trans (htail.cons (v * primaryAngularRise u))

theorem primaryOutputValues_length (qs : List (PrimaryAngularStep d))
    (y : Point d) (v : ℝ) :
    (primaryOutputValues qs y v).length = qs.length + 1 := by
  induction qs generalizing v with
  | nil => rfl
  | cons q qs ih =>
    rw [primaryOutputValues, List.length_cons, ih, List.length_cons]

theorem primaryInputValues_length (qs : List (PrimaryAngularStep d))
    (y : Point d) (v : ℝ) :
    (primaryInputValues qs y v).length = qs.length + 1 := by
  rw [(primaryInputValues_perm_output qs y v).length_eq, primaryOutputValues_length]

theorem primaryInputValues_filter_count (qs : List (PrimaryAngularStep d))
    (y : Point d) (v : ℝ) (p : ℝ → Bool) :
    ((primaryInputValues qs y v).filter p).length =
      ((primaryOutputValues qs y v).filter p).length :=
  ((primaryInputValues_perm_output qs y v).filter p).length_eq

theorem primaryLowPrefix_append (qs rs : List (PrimaryAngularStep d)) (y : Point d) :
    primaryLowPrefix (qs ++ rs) y = primaryLowPrefix qs y * primaryLowPrefix rs y := by
  induction qs with
  | nil => simp only [List.nil_append, primaryLowPrefix, one_mul]
  | cons q qs ih =>
    simp only [List.cons_append, primaryLowPrefix, ih, mul_assoc]

end HighDimensionalNeumannPolya
