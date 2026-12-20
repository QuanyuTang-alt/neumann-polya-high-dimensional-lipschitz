module

public import HighDimensionalNeumannPolya.FrequencyWeightAlgebra
public import HighDimensionalNeumannPolya.SourceDenominatorNormalization

/-!
The actual inverse normalized denominator is multiplication by
`(d_r(ξ)^2 + l m_c(ξ))^(-1/2)` on the coefficient space.
All symbol bounds and positivity conditions are proved from the source
parameters, including the admissible modulation-coordinate bounds.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

theorem frozenDSymbol_continuous (ε : ℝ≥0) (t : ℝ) (r : Point d) :
    Continuous (frozenDSymbol ε t r) := by
  unfold frozenDSymbol
  have hm : Continuous (physicalMomentum (d := d)) :=
    (continuous_const : Continuous fun _ : Point d => (2 * Real.pi : ℝ)).smul continuous_id
  exact ((continuous_const.add (regularization_continuous ε)).add
    (continuous_const.mul (hm.inner continuous_const))).add continuous_const

def sourceDenominatorWeight (ε : ℝ≥0) (R : ℝ≥0) (t : ℝ) (r : Point d) :
    FrequencyWeight d R where
  symbol := frozenDSymbol ε t r
  measurable := (frozenDSymbol_continuous ε t r).measurable
  bound := ⟨|t| + (regularizationWeight (d := d) ε R).bound +
    2 * (2 * Real.pi * R) * ‖r‖ + ‖r‖ ^ 2, by positivity⟩
  abs_le ξ hξ := by
    have hg := (regularizationWeight (d := d) ε R).abs_le ξ hξ
    have hi : |⟪physicalMomentum ξ, r⟫_ℝ| ≤ (2 * Real.pi * R) * ‖r‖ := by
      apply (abs_real_inner_le_norm _ _).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg r)
      rw [norm_physicalMomentum]
      exact mul_le_mul_of_nonneg_left hξ (by positivity)
    unfold frozenDSymbol
    calc
      _ ≤ |t| + |regularization ε ξ| + 2 * |⟪physicalMomentum ξ, r⟫_ℝ| + ‖r‖ ^ 2 := by
        apply (abs_add_le _ _).trans
        rw [show |‖r‖ ^ 2| = ‖r‖ ^ 2 from abs_of_nonneg (sq_nonneg ‖r‖)]
        refine add_le_add ?_ le_rfl
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by
        change |t| + |regularization ε ξ| + 2 * |⟪physicalMomentum ξ, r⟫_ℝ| + ‖r‖ ^ 2 ≤
          |t| + (regularizationWeight (d := d) ε R).bound +
            2 * (2 * Real.pi * R) * ‖r‖ + ‖r‖ ^ 2
        change |regularization ε ξ| ≤ (regularizationWeight (d := d) ε R).bound at hg
        linarith only [hg, hi]

theorem sourceDenominatorWeight_operator (ε : ℝ≥0) (R : ℝ≥0) (t : ℝ)
    (r : Point d) :
    (sourceDenominatorWeight ε R t r).operator =
      frozenDenominator R (regularizationWeight ε R) t r :=
  FrequencyWeight.operator_eq_of_coeFn _ _
    (sourceDenominator_coeFn ε R t r)

def sourceDenominatorSquareWeight (ε : ℝ≥0) (R : ℝ≥0) (p t l : ℝ) (r : Point d) :
    FrequencyWeight d R :=
  ((sourceDenominatorWeight ε R t r).mul (sourceDenominatorWeight ε R t r)).add
    ((centralCutoffWeight p R).scale l)

theorem sourceDenominatorSquareWeight_symbol (ε : ℝ≥0) (R : ℝ≥0)
    (p t l : ℝ) (r ξ : Point d) :
    (sourceDenominatorSquareWeight ε R p t l r).symbol ξ =
      (frozenDSymbol ε t r ξ) ^ 2 +
        l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p) := by
  change frozenDSymbol ε t r ξ * frozenDSymbol ε t r ξ +
    l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p) = _
  simp only [pow_two]

theorem sourceDenominatorSquareWeight_operator (ε : ℝ≥0) (R : ℝ≥0)
    (p t l : ℝ) (r : Point d) :
    (sourceDenominatorSquareWeight ε R p t l r).operator =
      sourceDenominatorSquare ε R p t l r := by
  rw [sourceDenominatorSquareWeight, FrequencyWeight.add_operator,
    FrequencyWeight.mul_operator, FrequencyWeight.scale_operator,
    sourceDenominatorWeight_operator]
  rfl

theorem sourceDenominatorSquareWeight_ge (ε : ℝ≥0) (R : ℝ≥0)
    (p t l : ℝ) (ht : 0 ≤ t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (ξ : Point d) :
    t ^ 2 ≤ (sourceDenominatorSquareWeight ε R p t l r).symbol ξ := by
  rw [sourceDenominatorSquareWeight_symbol]
  have hg := frozenDSymbol_ge ε t r ξ hr
  have hs : t ^ 2 ≤ (frozenDSymbol ε t r ξ) ^ 2 := by
    exact (sq_le_sq₀ ht (ht.trans hg)).mpr hg
  exact hs.trans (le_add_of_nonneg_right
    (mul_nonneg hl (FrozenTrial.centralCutoff_nonneg _)))

def sourceInverseDenominatorWeight (ε : ℝ≥0) (R : ℝ≥0)
    (p t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) : FrequencyWeight d R :=
  (sourceDenominatorSquareWeight ε R p t l r).inverseSqrt (t ^ 2) (sq_pos_of_pos ht)
    (sourceDenominatorSquareWeight_ge ε R p t l ht.le hl r hr)

theorem sourceInverseDenominatorWeight_operator (ε : ℝ≥0) (R : ℝ≥0)
    (p t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    inverseDenominatorSqrt (sourceDenominatorSquare ε R p t l r) =
      (sourceInverseDenominatorWeight ε R p t l ht hl r hr).operator := by
  rw [← sourceDenominatorSquareWeight_operator]
  exact FrequencyWeight.inverseSqrt_operator _ (t ^ 2) (sq_pos_of_pos ht)
    (sourceDenominatorSquareWeight_ge ε R p t l ht.le hl r hr)

theorem sourceInverseDenominator_coeFn (ε : ℝ≥0) (R : ℝ≥0)
    (p t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (u : frequencySpace (d := d) R) :
    (inverseDenominatorSqrt (sourceDenominatorSquare ε R p t l r) u).val =ᵐ[volume]
      fun ξ => (((Real.sqrt ((frozenDSymbol ε t r ξ) ^ 2 +
        l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p)))⁻¹ : ℝ) : ℂ) *
          u.val ξ := by
  rw [sourceInverseDenominatorWeight_operator ε R p t l ht hl r hr]
  apply ((sourceInverseDenominatorWeight ε R p t l ht hl r hr).operator_coeFn u).trans
  exact Filter.Eventually.of_forall fun ξ => by
    change (((Real.sqrt ((sourceDenominatorSquareWeight ε R p t l r).symbol ξ))⁻¹ : ℝ) :
      ℂ) * u.val ξ = _
    rw [sourceDenominatorSquareWeight_symbol]

theorem sourceInverseDenominator_norm_apply_le (ε : ℝ≥0) (R : ℝ≥0)
    (p t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (u : frequencySpace (d := d) R) :
    ‖inverseDenominatorSqrt (sourceDenominatorSquare ε R p t l r) u‖ ≤ t⁻¹ * ‖u‖ := by
  rw [sourceInverseDenominatorWeight_operator ε R p t l ht hl r hr]
  have hb : ((sourceInverseDenominatorWeight ε R p t l ht hl r hr).bound : ℝ) = t⁻¹ :=
    congrArg Inv.inv (Real.sqrt_sq ht.le)
  exact (norm_frequencyMultiplier_apply_le R _ _ _ _ u).trans_eq
    (congrArg (fun b : ℝ => b * ‖u‖) hb)

theorem sourceNormalizedTrial_eq_weighted_numerator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (p t a l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let R := frozenFrequencyRadius ε p t
    let W := (sourceInverseDenominatorWeight ε R p t l ht hl r hr).operator
    sourceNormalizedTrial Ω ε p t a l ht hl r hr =
      W * frozenNumerator Ω R (cutoffRootWeight ε p t a R) (regularizationWeight ε R) p t *
        W := by
  dsimp only
  change inverseDenominatorSqrt (sourceDenominatorSquare ε (frozenFrequencyRadius ε p t)
    p t l r) * _ * inverseDenominatorSqrt
      (sourceDenominatorSquare ε (frozenFrequencyRadius ε p t) p t l r) = _
  rw [sourceInverseDenominatorWeight_operator ε _ p t l ht hl r hr]

end HighDimensionalNeumannPolya.ComplexNeumann
