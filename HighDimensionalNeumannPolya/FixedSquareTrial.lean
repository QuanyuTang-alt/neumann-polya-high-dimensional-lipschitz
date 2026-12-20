module

public import HighDimensionalNeumannPolya.ConstantCutoffNumerator
public import HighDimensionalNeumannPolya.UntruncatedNumeratorClasses
public import HighDimensionalNeumannPolya.OriginalSquareOperatorClass

/-! Identification of the operator in the frame average with the exact
positive-index trial on the band of contributing frequencies. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open ComplexNeumann
open NeumannProduct (Point)

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
  (ε : ℝ≥0) {a t l : ℝ}

def fixedCutoffTrial (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i, |r i| ≤ ε * decayWeight i.val) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  let m := (frozenInverseBoundedSymbol ε ((d : ℝ)/2) t l ht hl r hr).operator volume
  m * originalCutoffNumerator hf hL ε ha ht * m

theorem fixedCutoffTrial_lift (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i, |r i| ≤ ε * decayWeight i.val) :
    fixedCutoffTrial ε hf hL ha ht hl r hr =
      frequencyLift (frozenFrequencyRadius ε ((d : ℝ)/2) t)
        (sourceSpatialCutoffNormalizedTrial hf hL ε ((d : ℝ)/2) t a l r) := by
  unfold fixedCutoffTrial
  dsimp only
  rw [originalCutoffNumerator_eq_coefficientLift, multiplier_sandwich_frequencyLift,
    coefficient_frozenInverse]
  rfl

theorem fixedCutoffTrial_index (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i, |r i| ≤ ε * decayWeight i.val) :
    operatorPositiveIndex (fixedCutoffTrial ε hf hL ha ht hl r hr - 1) ≤
      wholeSpaceCutoffIndex hf hL ((d : ℝ)/2) := by
  rw [fixedCutoffTrial_lift]
  exact liftedSpatialCutoffNormalizedTrial_index_le_wholeSpaceCutoffIndex hf hL
    hfinite ε _ t a l ht hl r hr

theorem frozen_product_right (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i, |r i| ≤ ε * decayWeight i.val) (m n : ℕ) :
    (originalSignedProductSymbol ε ha ht m n).operator volume *
      (frozenInverseBoundedSymbol ε ((d : ℝ)/2) t l ht hl r hr).operator volume =
        (fixedProductWordSymbol ε a ha t l ht hl r hr ⟨m,n,1⟩).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  simp only [boundedSymbolMul, fixedProductWordSymbol, originalSignedProductSymbol_symbol,
    frozenFixedProductBoundedSymbol_symbol, pow_one, frozenInverseBoundedSymbol,
    Complex.ofReal_mul]

theorem frozen_sandwich_algebra {R : Type*} [Ring R] (M P U V K J : R)
    (hu : M * U = U * M) (hv : M * V = V * M) :
    M * (V * P * U + U * P * V - U * P * K * P * U + U * J * U) * M =
      V * M * P * (U * M) + U * M * P * (V * M) - U * M * P * K * P * (U * M) +
        U * M * J * (U * M) := by
  simp only [mul_add, mul_sub, add_mul, sub_mul, ← mul_assoc, hu, hv]

theorem fixedSquareNumerator_eq_trial (Ω : Opens (Point d))
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i, |r i| ≤ ε * decayWeight i.val) :
    fixedSquareNumerator Ω ε a ha t l ht hl r hr =
      fixedCutoffTrial ε (constantCutoff_admissible Ω) le_rfl ha ht hl r hr := by
  unfold fixedCutoffTrial
  dsimp only
  rw [constantCutoff_numerator, originalSignedNumerator, originalSignedDisplacement,
    threeWeightNumerator, frozen_sandwich_algebra _ _ _ _ _ _
      (boundedSymbol_operator_mul_comm _ _ _) (boundedSymbol_operator_mul_comm _ _ _),
    frozen_product_right, frozen_product_right,
    originalSignedProductSymbol_eq_fixed ε ha ht hl r hr 0 1]
  rfl

theorem fixedSquareNumerator_strict_index (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hd : 0 < d)
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i, |r i| ≤ ε * decayWeight i.val) :
    operatorPositiveIndex (fixedSquareNumerator Ω ε a ha t l ht hl r hr - 1) ≤
      count Ω ((d : ℝ)/2) := by
  rw [fixedSquareNumerator_eq_trial, fixedCutoffTrial_lift]
  exact liftedSpatialCutoffNormalizedTrial_index_le_count _ _ hfinite ε _ t a l
    (div_pos (by exact_mod_cast hd) (by norm_num)) ht hl r hr

end HighDimensionalNeumannPolya
