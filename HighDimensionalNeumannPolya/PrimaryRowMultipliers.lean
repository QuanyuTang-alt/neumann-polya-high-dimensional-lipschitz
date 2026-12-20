module

public import HighDimensionalNeumannPolya.PrimarySignedRowWeights
public import HighDimensionalNeumannPolya.SourceLayerFiniteSums

/-!
Actual smooth primary row weights and matrix entries as physical
source factors and bounded Fourier-space L² multipliers.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem primaryOutputWeight_contDiff (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) {n : ℕ∞} :
    ContDiff ℝ n (primaryOutputWeight qs i) := by
  cases h : primaryRowLabel qs i with
  | none =>
    have hi := (primaryRowLabel_none_iff qs i).mp h
    rw [hi, primaryOutputWeight_central]
    exact primaryLowPrefix_contDiff qs
  | some q =>
    rw [primaryOutputWeight_ordinary qs i q h]
    exact primaryHighWeight_contDiff _ _

theorem primaryOutputWeight_norm_le (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) (y : Point d) :
    ‖primaryOutputWeight qs i y‖ ≤ 1 := by
  rw [primaryOutputWeight_eq_label]
  cases primaryRowLabel qs i with
  | none => exact primaryLowPrefix_norm_le _ y
  | some q => exact primaryHighWeight_norm_le _ q y

theorem primaryOutputWeight_fderiv_le (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) (y : Point d) :
    ‖fderiv ℝ (primaryOutputWeight qs i) y‖ ≤
      ((primaryRowPosition qs.length i : ℝ) + 1) *
        (primaryAngularDerivativeBound : ℝ) := by
  cases h : primaryRowLabel qs i with
  | none =>
    have hi := (primaryRowLabel_none_iff qs i).mp h
    rw [hi, primaryOutputWeight_central, primaryCentralSlot_position]
    exact (primaryLowPrefix_fderiv_le qs y).trans
      (mul_le_mul_of_nonneg_right (by linarith) primaryAngularDerivativeBound.coe_nonneg)
  | some q =>
    rw [primaryOutputWeight_ordinary qs i q h]
    simpa only [primaryRowPrefix_length] using
      primaryHighWeight_fderiv_le (primaryRowPrefix qs i) q y

theorem primaryOutputWeight_fderiv_le_twice_index (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) (y : Point d) :
    ‖fderiv ℝ (primaryOutputWeight qs i) y‖ ≤
      (2 * primaryRowIndex qs.length i : ℕ) *
        (primaryAngularDerivativeBound : ℝ) := by
  apply (primaryOutputWeight_fderiv_le qs i y).trans
  apply mul_le_mul_of_nonneg_right _ primaryAngularDerivativeBound.coe_nonneg
  have hn : primaryRowPosition qs.length i + 1 ≤ 2 * primaryRowIndex qs.length i := by
    unfold primaryRowIndex
    omega
  exact_mod_cast hn

def primaryOutputAngularSourceFactor (ε : ℝ≥0) (t : ℝ)
    (qs : List (PrimaryAngularStep d)) (i : PrimarySlots qs.length) :
    ComplexSourceFactor ε t d :=
  physicalAngularFactor ε t (primaryOutputWeight qs i)
    (by positivity : 0 ≤ (2 * primaryRowIndex qs.length i : ℕ) *
      (primaryAngularDerivativeBound : ℝ))
    (primaryOutputWeight_contDiff qs i)
    (fun y => by simpa only [← Real.norm_eq_abs] using primaryOutputWeight_norm_le qs i y)
    (primaryOutputWeight_fderiv_le_twice_index qs i)

def primaryEntryAngularSourceFactor (ε : ℝ≥0) (t : ℝ)
    (qs : List (PrimaryAngularStep d)) (i j : PrimarySlots qs.length) :
    ComplexSourceFactor ε t d :=
  physicalAngularFactor ε t (fun y => primarySplittingMatrix qs y i j)
    (by positivity : 0 ≤ (2 * primaryRowIndex qs.length i : ℕ) *
      (primaryRotationDerivativeBound : ℝ))
    (primarySplittingMatrix_entry_contDiff qs i j)
    (fun y => by simpa only [← Real.norm_eq_abs] using
      primarySplittingMatrix_entry_norm_le qs y i j)
    (primarySplittingMatrix_row_fderiv_le_twice_index qs i j)

def primaryOutputWeightSymbol (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) : BoundedSymbol (Point d) where
  symbol ξ := (primaryOutputWeight qs i (physicalMomentum ξ) : ℂ)
  measurable := (Complex.continuous_ofReal.comp
    ((primaryOutputWeight_contDiff qs i (n := 1)).continuous.comp
      (by unfold physicalMomentum; fun_prop))).measurable
  bound := 1
  norm_le ξ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one] using
      primaryOutputWeight_norm_le qs i (physicalMomentum ξ)

def primaryEntrySymbol (qs : List (PrimaryAngularStep d))
    (i j : PrimarySlots qs.length) : BoundedSymbol (Point d) where
  symbol ξ := (primarySplittingMatrix qs (physicalMomentum ξ) i j : ℂ)
  measurable := (Complex.continuous_ofReal.comp
    ((primarySplittingMatrix_entry_contDiff qs i j (n := 1)).continuous.comp
      (by unfold physicalMomentum; fun_prop))).measurable
  bound := 1
  norm_le ξ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one] using
      primarySplittingMatrix_entry_norm_le qs (physicalMomentum ξ) i j

theorem primaryOutputWeightSymbol_selfAdjoint (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) :
    IsSelfAdjoint ((primaryOutputWeightSymbol qs i).operator volume) :=
  BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _)

theorem primaryEntrySymbol_selfAdjoint (qs : List (PrimaryAngularStep d))
    (i j : PrimarySlots qs.length) :
    IsSelfAdjoint ((primaryEntrySymbol qs i j).operator volume) :=
  BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _)

theorem primaryEntrySymbol_zero_off_columns (qs : List (PrimaryAngularStep d))
    (i j : PrimarySlots qs.length) (hj : j ∉ primaryRowColumns qs.length i) :
    (primaryEntrySymbol qs i j).operator volume = 0 := by
  apply norm_le_zero_iff.mp
  have he : (primaryEntrySymbol qs i j).operator volume =
      (boundedSymbolFinsetSum (∅ : Finset Unit)
        (fun _ => boundedSymbolOne (α := Point d))).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    change (primarySplittingMatrix qs (physicalMomentum ξ) i j : ℂ) = _
    rw [primarySplittingMatrix_zero_off_rowColumns qs _ i j hj]
    simp only [Complex.ofReal_zero, boundedSymbolFinsetSum, Finset.sum_empty]
  rw [he, boundedSymbolFinsetSum_operator, Finset.sum_empty, norm_zero]

theorem primaryEntrySymbol_row_square_sum (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) :
    (∑ j, (primaryEntrySymbol qs i j).operator volume *
      (primaryEntrySymbol qs i j).operator volume) = 1 := by
  simp_rw [← boundedSymbolMul_operator]
  rw [← boundedSymbolFinsetSum_operator]
  calc
    _ = (boundedSymbolOne (α := Point d)).operator volume := by
      apply BoundedSymbol.operator_eq_of_symbol_eq
      intro ξ
      change (∑ j, (primarySplittingMatrix qs (physicalMomentum ξ) i j : ℂ) *
        (primarySplittingMatrix qs (physicalMomentum ξ) i j : ℂ)) = 1
      simpa only [← pow_two, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        Complex.ofReal_one] using
        congrArg Complex.ofReal (primarySplittingMatrix_row_sq_sum qs (physicalMomentum ξ) i)
    _ = 1 := boundedSymbolOne_operator volume

theorem primaryEntrySymbol_row_cross_sum (qs : List (PrimaryAngularStep d))
    (i m : PrimarySlots qs.length) :
    (∑ j, (primaryEntrySymbol qs i j).operator volume *
      (primaryEntrySymbol qs m j).operator volume) = if i = m then 1 else 0 := by
  simp_rw [← boundedSymbolMul_operator]
  rw [← boundedSymbolFinsetSum_operator]
  by_cases him : i = m
  · subst m
    rw [ite_eq_left rfl]
    rw [boundedSymbolFinsetSum_operator]
    simp_rw [boundedSymbolMul_operator]
    exact primaryEntrySymbol_row_square_sum qs i
  · rw [ite_eq_right him]
    have h : ∀ ξ : Point d, ∑ j,
        (primarySplittingMatrix qs (physicalMomentum ξ) i j : ℂ) *
          (primarySplittingMatrix qs (physicalMomentum ξ) m j : ℂ) = 0 := by
      intro ξ
      have he := congrArg (fun M => M i m) (primarySplittingMatrix_orthogonal qs (physicalMomentum ξ))
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, him,
        ↓reduceIte] at he
      simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_zero] using
        congrArg Complex.ofReal he
    have he : (boundedSymbolFinsetSum Finset.univ
        (fun j => boundedSymbolMul (primaryEntrySymbol qs i j)
          (primaryEntrySymbol qs m j))).operator volume =
        (boundedSymbolFinsetSum (∅ : Finset Unit)
          (fun _ => boundedSymbolOne (α := Point d))).operator volume :=
      BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun ξ => by
        simpa only [boundedSymbolFinsetSum, boundedSymbolMul, primaryEntrySymbol,
          Finset.sum_empty] using h ξ)
    rw [he, boundedSymbolFinsetSum_operator, Finset.sum_empty]

end HighDimensionalNeumannPolya
