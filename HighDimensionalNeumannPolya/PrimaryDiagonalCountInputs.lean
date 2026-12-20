module

public import HighDimensionalNeumannPolya.PrimaryDiagonalSpectrum
public import HighDimensionalNeumannPolya.PaperDiagonalSignedCountEstimate
public import HighDimensionalNeumannPolya.PaperDiagonalCutoffClassicalCountEstimate

/-!
Actual finite primary row partitions and dimension-independent absorption
of their column and angular derivative costs.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem primarySplittingMatrix_columns_sq_sum (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) (y : Point d) :
    ∑ n ∈ primaryRowColumns qs.length i,
      primarySplittingMatrix qs y i n * primarySplittingMatrix qs y i n = 1 := by
  have he : (∑ n ∈ primaryRowColumns qs.length i, (primarySplittingMatrix qs y i n) ^ 2) =
      ∑ n, (primarySplittingMatrix qs y i n) ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro n _ hn
    rw [primarySplittingMatrix_zero_off_rowColumns qs y i n hn, zero_pow (by norm_num)]
  simpa only [pow_two] using he.trans (primarySplittingMatrix_row_sq_sum qs y i)

theorem primaryOutputWeight_abs_le (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) (y : Point d) :
    |primaryOutputWeight qs i y| ≤ 1 := by
  simpa only [Real.norm_eq_abs] using primaryOutputWeight_norm_le qs i y

theorem primarySplittingMatrix_entry_abs_le (qs : List (PrimaryAngularStep d))
    (i n : PrimarySlots qs.length) (y : Point d) :
    |primarySplittingMatrix qs y i n| ≤ 1 := by
  simpa only [Real.norm_eq_abs] using primarySplittingMatrix_entry_norm_le qs y i n

theorem primaryEntrySymbol_eq_angularBoundedSymbol (qs : List (PrimaryAngularStep d))
    (i n : PrimarySlots qs.length) :
    primaryEntrySymbol qs i n =
      angularBoundedSymbol (fun y => primarySplittingMatrix qs y i n)
        (primarySplittingMatrix_entry_contDiff qs i n)
        (primarySplittingMatrix_entry_abs_le qs i n) := rfl

theorem primaryOutputWeightSymbol_eq_angularBoundedSymbol (qs : List (PrimaryAngularStep d))
    (i : PrimarySlots qs.length) :
    primaryOutputWeightSymbol qs i =
      angularBoundedSymbol (primaryOutputWeight qs i) (primaryOutputWeight_contDiff qs i)
        (primaryOutputWeight_abs_le qs i) := rfl

theorem primaryCompleteOutputWeight_ordinary_support
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (q : PrimaryAngularStep d)
    (hq : primaryRowLabel (primarySignedSteps (List.finRange d)) i = some q)
    (y : Point d) (hy : primaryOutputWeight (primarySignedSteps (List.finRange d)) i y ≠ 0) :
    1 / 25 ≤ primaryAngularSign q.2 * y q.1 := by
  simpa only [signedPrimaryCoordinate_sign_mul] using
    primaryCompleteOutputWeight_active i q hq y hy

theorem primaryCompleteOutputWeight_central_support
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (hi : primaryRowLabel (primarySignedSteps (List.finRange d)) i = none)
    (y : Point d) (hy : primaryOutputWeight (primarySignedSteps (List.finRange d)) i y ≠ 0)
    (j : Fin d) : |y j| ≤ 1 / 5 := by
  have hb : PhysicalBandSupported Finset.univ
      (primaryOutputWeight (primarySignedSteps (List.finRange d)) i) := by
    simpa only [primaryCompleteRowBand, hi] using primaryCompleteOutputWeight_band i
  have hmem : y ∈ coordinateBand Finset.univ (1 / 5) := by
    by_contra hn
    exact hy (hb y hn)
  exact hmem j (Finset.mem_univ j)

def primaryOutputDerivativeBudget (n : ℕ) : ℝ :=
  (2 * n : ℕ) * (primaryAngularDerivativeBound : ℝ)

def primaryEntryDerivativeBudget (n : ℕ) : ℝ :=
  (2 * n : ℕ) * (primaryRotationDerivativeBound : ℝ)

def primaryRowCountCostConstant : ℝ :=
  16 * (1 + 2 * ((primaryAngularDerivativeBound : ℝ) +
    (primaryRotationDerivativeBound : ℝ))) ^ 20

theorem primaryRowCountCostConstant_nonneg : 0 ≤ primaryRowCountCostConstant := by
  unfold primaryRowCountCostConstant
  positivity

theorem primaryRowCountCost_polynomial_bound (n c : ℕ) (hc : c ≤ 2 * (n + 1) + 1) :
    (1 + (c : ℝ)) ^ 2 *
      (1 + (primaryOutputDerivativeBudget (n + 1) + primaryEntryDerivativeBudget (n + 1))) ^ 20 ≤
        primaryRowCountCostConstant * (1 + (n : ℝ)) ^ 22 := by
  let S : ℝ := (primaryAngularDerivativeBound : ℝ) + (primaryRotationDerivativeBound : ℝ)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hc' : 1 + (c : ℝ) ≤ 4 * (1 + (n : ℝ)) := by
    have he : (c : ℝ) ≤ 2 * ((n : ℝ) + 1) + 1 := by exact_mod_cast hc
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hd : 1 + (primaryOutputDerivativeBudget (n + 1) + primaryEntryDerivativeBudget (n + 1)) ≤
      (1 + 2 * S) * (1 + (n : ℝ)) := by
    dsimp only [primaryOutputDerivativeBudget, primaryEntryDerivativeBudget, S]
    push_cast
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hdnonneg : 0 ≤ 1 +
      (primaryOutputDerivativeBudget (n + 1) + primaryEntryDerivativeBudget (n + 1)) := by
    dsimp only [primaryOutputDerivativeBudget, primaryEntryDerivativeBudget]
    positivity
  calc
    _ ≤ (4 * (1 + (n : ℝ))) ^ 2 * ((1 + 2 * S) * (1 + (n : ℝ))) ^ 20 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hc' 2)
        (pow_le_pow_left₀ hdnonneg hd 20) (by positivity) (by positivity)
    _ = _ := by
      dsimp only [primaryRowCountCostConstant, S]
      rw [show 22 = 2 + 20 by norm_num, pow_add]
      simp only [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
      ac_rfl

theorem exists_primaryRowCountCost_absorption (ε : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n c : ℕ, c ≤ 2 * (n + 1) + 1 →
      (1 + (c : ℝ)) ^ 2 *
        (1 + (primaryOutputDerivativeBudget (n + 1) + primaryEntryDerivativeBudget (n + 1))) ^ 20 *
          Real.exp (-sourceColumnWordRate ε * ((n + 1 : ℕ) : ℝ) / 2) ≤
            K * Real.exp (-sourceColumnWordRate ε * ((n + 1 : ℕ) : ℝ) / 4) := by
  obtain ⟨K, hK, hbnd⟩ := exists_polynomial_density_absorption
    (show 0 < sourceColumnWordRate ε / 2 by linarith [sourceColumnWordRate_pos ε])
    primaryRowCountCostConstant_nonneg 22
  refine ⟨K, hK, ?_⟩
  intro n c hc
  have hpoly := (primaryRowCountCost_polynomial_bound n c hc).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ))
        (by push_cast; linarith : 1 + (n : ℝ) ≤ 1 + ((n + 1 : ℕ) : ℝ)) 22)
      primaryRowCountCostConstant_nonneg)
  have he := hbnd (n + 1) _ hpoly
  convert he using 1 <;> congr 1 <;> congr 1 <;> ring

theorem abs_le_primaryRowCountCost {ε : ℝ≥0} {A F C K : ℝ} {n c : ℕ}
    (hF : 0 ≤ F) (hC : 0 ≤ C)
    (h : |A| ≤ F * C * (1 + (c : ℝ)) ^ 2 *
      (1 + (primaryOutputDerivativeBudget (n + 1) + primaryEntryDerivativeBudget (n + 1))) ^ 20 *
        Real.exp (-sourceColumnWordRate ε * ((n + 1 : ℕ) : ℝ) / 2))
    (hcost : (1 + (c : ℝ)) ^ 2 *
      (1 + (primaryOutputDerivativeBudget (n + 1) + primaryEntryDerivativeBudget (n + 1))) ^ 20 *
        Real.exp (-sourceColumnWordRate ε * ((n + 1 : ℕ) : ℝ) / 2) ≤
          K * Real.exp (-sourceColumnWordRate ε * ((n + 1 : ℕ) : ℝ) / 4)) :
    |A| ≤ F * (C * K + 1) * Real.exp (-sourceColumnWordRate ε * ((n + 1 : ℕ) : ℝ) / 4) := by
  calc
    _ ≤ (F * C) * ((1 + (c : ℝ)) ^ 2 *
        (1 + (primaryOutputDerivativeBudget (n + 1) + primaryEntryDerivativeBudget (n + 1))) ^ 20 *
          Real.exp (-sourceColumnWordRate ε * ((n + 1 : ℕ) : ℝ) / 2)) :=
      h.trans_eq (by ac_rfl)
    _ ≤ (F * C) * (K * Real.exp (-sourceColumnWordRate ε * ((n + 1 : ℕ) : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_left hcost (mul_nonneg hF hC)
    _ = F * (C * K) * Real.exp (-sourceColumnWordRate ε * ((n + 1 : ℕ) : ℝ) / 4) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hF) (Real.exp_pos _).le

end HighDimensionalNeumannPolya
