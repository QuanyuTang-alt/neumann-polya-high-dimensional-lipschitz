module

public import HighDimensionalNeumannPolya.RadialDampedAngularPaths

/-!
Exact finite-word displacement bookkeeping. The second commutator has
one diagonal insertion at each edge and two copies for each pair of
distinct edges. This is an operator identity, with no
error term and no assumption of commuting word factors.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace HighDimensionalNeumannPolya

section Ring

variable {A : Type*} [Ring A]

def innerWordCommutator (c a : A) : A := c * a - a * c

def firstWordInsertions (c : A) : List A → List A
  | [] => []
  | a :: as => (innerWordCommutator c a * as.prod) ::
      (firstWordInsertions c as).map (fun x => a * x)

def secondWordInsertions (c : A) : List A → List A
  | [] => []
  | a :: as =>
    (innerWordCommutator c (innerWordCommutator c a) * as.prod) ::
      ((firstWordInsertions c as).map (fun x => innerWordCommutator c a * x) ++
        (firstWordInsertions c as).map (fun x => innerWordCommutator c a * x) ++
          (secondWordInsertions c as).map (fun x => a * x))

theorem finiteWord_sum_left_mul (c : A) (as : List A) :
    (as.map (fun x => c * x)).sum = c * as.sum := by
  simpa only [List.map_id_fun, id_eq] using List.sum_map_mul_left as id c

theorem firstWordInsertions_length (c : A) (as : List A) :
    (firstWordInsertions c as).length = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [firstWordInsertions, List.length_cons, List.length_map, ih]

theorem secondWordInsertions_length (c : A) (as : List A) :
    (secondWordInsertions c as).length = as.length ^ 2 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [secondWordInsertions, List.length_cons, List.length_append,
      List.length_map, firstWordInsertions_length, ih]
    ring

theorem innerWordCommutator_mul (c a b : A) :
    innerWordCommutator c (a * b) =
      innerWordCommutator c a * b + a * innerWordCommutator c b := by
  unfold innerWordCommutator
  noncomm_ring

theorem innerWordCommutator_second_mul (c a b : A) :
    innerWordCommutator c (innerWordCommutator c (a * b)) =
      innerWordCommutator c (innerWordCommutator c a) * b +
        innerWordCommutator c a * innerWordCommutator c b +
          innerWordCommutator c a * innerWordCommutator c b +
            a * innerWordCommutator c (innerWordCommutator c b) := by
  unfold innerWordCommutator
  noncomm_ring

theorem firstWordInsertions_sum (c : A) (as : List A) :
    (firstWordInsertions c as).sum = innerWordCommutator c as.prod := by
  induction as with
  | nil => simp only [firstWordInsertions, List.sum_nil, List.prod_nil,
      innerWordCommutator, mul_one, one_mul, sub_self]
  | cons a as ih =>
    simp only [firstWordInsertions, List.sum_cons, List.prod_cons,
      finiteWord_sum_left_mul, ih, innerWordCommutator_mul]

theorem secondWordInsertions_sum (c : A) (as : List A) :
    (secondWordInsertions c as).sum =
      innerWordCommutator c (innerWordCommutator c as.prod) := by
  induction as with
  | nil => simp only [secondWordInsertions, List.sum_nil, List.prod_nil,
      innerWordCommutator, mul_one, one_mul, sub_self, mul_zero, zero_mul]
  | cons a as ih =>
    simp only [secondWordInsertions, List.sum_cons, List.sum_append, List.prod_cons,
      finiteWord_sum_left_mul, firstWordInsertions_sum, ih,
      innerWordCommutator_second_mul]
    abel

end Ring

open MeasureTheory TopologicalSpace
open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem momentumDoubleCommutator_finite_word (t : ℝ)
    (as : List (FreeL2 d →L[ℂ] FreeL2 d)) :
    momentumDoubleCommutator t as.prod =
      ∑ i : Fin d, (secondWordInsertions ((shellMomentumSymbol t i).operator volume) as).sum := by
  unfold momentumDoubleCommutator
  apply Finset.sum_congr rfl
  intro i _
  rw [secondWordInsertions_sum]
  rfl

theorem multiplierCommutator_finite_word (m : BoundedSymbol (Point d))
    (as : List (FreeL2 d →L[ℂ] FreeL2 d)) :
    multiplierCommutator m as.prod = (firstWordInsertions (m.operator volume) as).sum := by
  rw [firstWordInsertions_sum]
  rfl

end HighDimensionalNeumannPolya
