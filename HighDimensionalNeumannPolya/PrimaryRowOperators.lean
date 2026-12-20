module

public import HighDimensionalNeumannPolya.PrimaryRowMultipliers
public import HighDimensionalNeumannPolya.OriginalSignedNumerator
public import HighDimensionalNeumannPolya.TraceApproximation
public import Mathlib.Algebra.Star.BigOperators

/-!
Literal primary row and block operators. Their finite support, trace
class, adjoint symmetry, classical scalar cancellation and off-diagonal
commutator identities hold for the actual L² multipliers.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def primaryRowConjugation (qs : List (PrimaryAngularStep d))
    (i m : PrimarySlots qs.length) (Z : FreeL2 d →L[ℂ] FreeL2 d) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  ∑ n, (primaryEntrySymbol qs i n).operator volume * Z *
    (primaryEntrySymbol qs m n).operator volume

def primaryBlockOperator (qs : List (PrimaryAngularStep d))
    (i m : PrimarySlots qs.length) (Z : FreeL2 d →L[ℂ] FreeL2 d) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (primaryOutputWeightSymbol qs i).operator volume *
    primaryRowConjugation qs i m Z *
      (primaryOutputWeightSymbol qs m).operator volume

theorem primaryRowConjugation_eq_columns (qs : List (PrimaryAngularStep d))
    (i m : PrimarySlots qs.length) (Z : FreeL2 d →L[ℂ] FreeL2 d) :
    primaryRowConjugation qs i m Z =
      ∑ n ∈ primaryRowColumns qs.length i,
        (primaryEntrySymbol qs i n).operator volume * Z *
          (primaryEntrySymbol qs m n).operator volume := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro n _ hn
  rw [primaryEntrySymbol_zero_off_columns qs i n hn, zero_mul, zero_mul]

theorem primaryRowConjugation_isTraceClass (qs : List (PrimaryAngularStep d))
    (i m : PrimarySlots qs.length) {Z : FreeL2 d →L[ℂ] FreeL2 d}
    (hZ : IsTraceClass Z) : IsTraceClass (primaryRowConjugation qs i m Z) :=
  IsTraceClass.finset_sum Finset.univ _
    (fun n _ => (hZ.comp_left ((primaryEntrySymbol qs i n).operator volume)).comp_right
      ((primaryEntrySymbol qs m n).operator volume))

theorem primaryBlockOperator_isTraceClass (qs : List (PrimaryAngularStep d))
    (i m : PrimarySlots qs.length) {Z : FreeL2 d →L[ℂ] FreeL2 d}
    (hZ : IsTraceClass Z) : IsTraceClass (primaryBlockOperator qs i m Z) :=
  ((primaryRowConjugation_isTraceClass qs i m hZ).comp_left
    ((primaryOutputWeightSymbol qs i).operator volume)).comp_right
      ((primaryOutputWeightSymbol qs m).operator volume)

theorem primaryRowConjugation_star (qs : List (PrimaryAngularStep d))
    (i m : PrimarySlots qs.length) {Z : FreeL2 d →L[ℂ] FreeL2 d}
    (hZ : IsSelfAdjoint Z) :
    star (primaryRowConjugation qs i m Z) = primaryRowConjugation qs m i Z := by
  unfold primaryRowConjugation
  change (starAddEquiv : (FreeL2 d →L[ℂ] FreeL2 d) ≃+
    (FreeL2 d →L[ℂ] FreeL2 d)) (∑ n, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  change star ((primaryEntrySymbol qs i n).operator volume * Z *
    (primaryEntrySymbol qs m n).operator volume) = _
  simp only [star_mul, hZ.star_eq,
    (primaryEntrySymbol_selfAdjoint qs i n).star_eq,
    (primaryEntrySymbol_selfAdjoint qs m n).star_eq, mul_assoc]

theorem primaryBlockOperator_star (qs : List (PrimaryAngularStep d))
    (i m : PrimarySlots qs.length) {Z : FreeL2 d →L[ℂ] FreeL2 d}
    (hZ : IsSelfAdjoint Z) :
    star (primaryBlockOperator qs i m Z) = primaryBlockOperator qs m i Z := by
  simp only [primaryBlockOperator, star_mul, primaryRowConjugation_star qs i m hZ,
    (primaryOutputWeightSymbol_selfAdjoint qs _).star_eq, mul_assoc]

theorem primaryRowConjugation_selfAdjoint (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) {Z : FreeL2 d →L[ℂ] FreeL2 d}
    (hZ : IsSelfAdjoint Z) : IsSelfAdjoint (primaryRowConjugation qs i i Z) :=
  primaryRowConjugation_star qs i i hZ

theorem primaryBlockOperator_selfAdjoint (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) {Z : FreeL2 d →L[ℂ] FreeL2 d}
    (hZ : IsSelfAdjoint Z) : IsSelfAdjoint (primaryBlockOperator qs i i Z) :=
  primaryBlockOperator_star qs i i hZ

theorem primaryRowConjugation_scalar (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) (m : BoundedSymbol (Point d)) :
    primaryRowConjugation qs i i (m.operator volume) = m.operator volume := by
  unfold primaryRowConjugation
  simp_rw [boundedSymbol_operator_mul_comm volume (primaryEntrySymbol qs i _) m, mul_assoc]
  rw [← Finset.mul_sum, primaryEntrySymbol_row_square_sum, mul_one]

theorem primaryBlockOperator_scalar (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) (m : BoundedSymbol (Point d)) :
    primaryBlockOperator qs i i (m.operator volume) =
      (primaryOutputWeightSymbol qs i).operator volume * m.operator volume *
        (primaryOutputWeightSymbol qs i).operator volume := by
  rw [primaryBlockOperator, primaryRowConjugation_scalar]

theorem primaryRowConjugation_off_diagonal (qs : List (PrimaryAngularStep d))
    (i m : PrimarySlots qs.length) (him : i ≠ m) (Z : FreeL2 d →L[ℂ] FreeL2 d) :
    primaryRowConjugation qs i m Z =
      ∑ n, ((primaryEntrySymbol qs i n).operator volume * Z -
        Z * (primaryEntrySymbol qs i n).operator volume) *
          (primaryEntrySymbol qs m n).operator volume := by
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  have he : (∑ n, Z * (primaryEntrySymbol qs i n).operator volume *
      (primaryEntrySymbol qs m n).operator volume) = 0 := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, primaryEntrySymbol_row_cross_sum qs i m,
      ite_eq_right him, mul_zero]
  rw [he, sub_zero]
  rfl

theorem primaryBlockOperator_off_diagonal (qs : List (PrimaryAngularStep d))
    (i m : PrimarySlots qs.length) (him : i ≠ m) (Z : FreeL2 d →L[ℂ] FreeL2 d) :
    primaryBlockOperator qs i m Z =
      (primaryOutputWeightSymbol qs i).operator volume *
        (∑ n, ((primaryEntrySymbol qs i n).operator volume * Z -
          Z * (primaryEntrySymbol qs i n).operator volume) *
            (primaryEntrySymbol qs m n).operator volume) *
        (primaryOutputWeightSymbol qs m).operator volume := by
  rw [primaryBlockOperator, primaryRowConjugation_off_diagonal qs i m him Z]

def originalPrimaryBlockOperator (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (i m : PrimarySlots (primarySignedSteps (List.finRange d)).length) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  primaryBlockOperator (primarySignedSteps (List.finRange d)) i m
    (originalSignedNumerator Ω ε ha ht)

theorem originalPrimaryBlockOperator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (i m : PrimarySlots (primarySignedSteps (List.finRange d)).length) :
    IsTraceClass (originalPrimaryBlockOperator Ω ε ha ht i m) :=
  primaryBlockOperator_isTraceClass _ i m
    (originalSignedNumerator_isTraceClass Ω hfinite ε ha ht)

theorem originalPrimaryBlockOperator_star (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (i m : PrimarySlots (primarySignedSteps (List.finRange d)).length) :
    star (originalPrimaryBlockOperator Ω ε ha ht i m) =
      originalPrimaryBlockOperator Ω ε ha ht m i :=
  primaryBlockOperator_star _ i m (originalSignedNumerator_selfAdjoint Ω ε ha ht)

theorem originalPrimaryBlockOperator_diagonal_selfAdjoint (Ω : Opens (Point d))
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length) :
    IsSelfAdjoint (originalPrimaryBlockOperator Ω ε ha ht i i) :=
  originalPrimaryBlockOperator_star Ω ε ha ht i i

end HighDimensionalNeumannPolya
