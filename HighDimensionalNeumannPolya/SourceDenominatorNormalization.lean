module

public import HighDimensionalNeumannPolya.DenominatorNormalization
public import HighDimensionalNeumannPolya.FrozenTrace

/-!
The actual penalized denominator square is strictly positive for
every positive shift and every allowed modulation. Its normalization
gives a genuine trace-class trial operator whose strict index above
one is bounded by the Neumann count.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def sourceDenominatorSquare (ε : ℝ≥0) (R : ℝ≥0) (p t l : ℝ) (r : Point d) :
    frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R :=
  let D := frozenDenominator R (regularizationWeight ε R) t r
  D * D + (l : ℂ) • (centralCutoffWeight (d := d) p R).operator

theorem sourceDenominatorSquare_selfAdjoint (ε : ℝ≥0) (R : ℝ≥0) (p t l : ℝ)
    (r : Point d) : IsSelfAdjoint (sourceDenominatorSquare ε R p t l r) := by
  let D := frozenDenominator R (regularizationWeight ε R) t r
  have hD : IsSelfAdjoint D := FrozenTrial.denominator_selfAdjoint (momentum R) (momentum_selfAdjoint R)
    (regularizationWeight ε R).operator (regularizationWeight ε R).operator_selfAdjoint
      t (fun i => r i)
  have hsq : IsSelfAdjoint (D * D) := by
    simpa only [hD.star_eq] using IsSelfAdjoint.star_mul_self D
  have hl : IsSelfAdjoint (l : ℂ) := by simp only [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]
  have hpen : IsSelfAdjoint ((l : ℂ) • (centralCutoffWeight (d := d) p R).operator) :=
    hl.smul (centralCutoffWeight (d := d) p R).operator_selfAdjoint
  change IsSelfAdjoint (D * D + (l : ℂ) • (centralCutoffWeight (d := d) p R).operator)
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪(D * D) u + ((l : ℂ) • (centralCutoffWeight (d := d) p R).operator) u, v⟫_ℂ =
    ⟪u, (D * D) v + ((l : ℂ) • (centralCutoffWeight (d := d) p R).operator) v⟫_ℂ
  rw [inner_add_left, inner_add_right]
  exact congrArg₂ (fun x y : ℂ => x + y) (hsq.isSymmetric u v) (hpen.isSymmetric u v)

theorem sourceDenominatorSquare_strictlyPositive (ε : ℝ≥0) (R : ℝ≥0)
    (p t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    IsStrictlyPositive (sourceDenominatorSquare ε R p t l r) := by
  exact operator_strictlyPositive_of_lower_bound (sourceDenominatorSquare ε R p t l r)
    (sourceDenominatorSquare_selfAdjoint ε R p t l r) (sq_pos_of_pos ht)
    (sourcePenalizedDenominator_coercive ε R p t l ht.le hl r hr)

def sourceNormalizedTrial (Ω : Opens (Point d)) (ε : ℝ≥0) (p t a l : ℝ)
    (_ht : 0 < t) (_hl : 0 ≤ l) (r : Point d)
    (_hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    frequencySpace (d := d) (frozenFrequencyRadius ε p t) →L[ℂ]
      frequencySpace (d := d) (frozenFrequencyRadius ε p t) :=
  let R := frozenFrequencyRadius ε p t
  normalizedNumerator
    (frozenNumerator Ω R (cutoffRootWeight ε p t a R) (regularizationWeight ε R) p t)
    (sourceDenominatorSquare ε R p t l r)

theorem sourceNormalizedTrial_selfAdjoint (Ω : Opens (Point d)) (ε : ℝ≥0) (p t a l : ℝ)
    (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    IsSelfAdjoint (sourceNormalizedTrial Ω ε p t a l ht hl r hr) :=
  normalizedNumerator_selfAdjoint
    (FrozenTrial.numerator_selfAdjoint _ _ _ (regularizationWeight ε _).operator_selfAdjoint p t) _

theorem sourceNormalizedTrial_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (p t a l : ℝ)
    (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    IsTraceClass (sourceNormalizedTrial Ω ε p t a l ht hl r hr) :=
  normalizedNumerator_isTraceClass (frozenNumerator_isTraceClass Ω hfinite
    (frozenFrequencyRadius ε p t) _ _ p t) _

theorem sourceNormalizedTrial_index_le_count (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (p t a l : ℝ)
    (hp : 0 < p) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    operatorPositiveIndex (sourceNormalizedTrial Ω ε p t a l ht hl r hr - 1) ≤
      count Ω p := by
  let R := frozenFrequencyRadius ε p t
  let Z := frozenNumerator Ω R (cutoffRootWeight ε p t a R) (regularizationWeight ε R) p t
  let B := sourceDenominatorSquare ε R p t l r
  have hindex := normalizedNumerator_index_le Z B
    (sourceDenominatorSquare_strictlyPositive ε R p t l ht hl r hr)
  have he : Z - B = sourceTrialOperator Ω ε p t a l r := by
    change Z - (frozenDenominator R (regularizationWeight ε R) t r *
      frozenDenominator R (regularizationWeight ε R) t r +
        (l : ℂ) • (centralCutoffWeight (d := d) p R).operator) =
      Z - frozenDenominator R (regularizationWeight ε R) t r *
        frozenDenominator R (regularizationWeight ε R) t r -
          (l : ℂ) • (centralCutoffWeight (d := d) p R).operator
    exact sub_add_eq_sub_sub Z _ _
  exact hindex.trans ((congrArg operatorPositiveIndex he).le.trans
    (source_trial_index_le_count Ω hfinite ε p t a l hp hl r))

theorem sourceNormalizedTrial_strict_spectralDimension_le_count (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (p t a l : ℝ)
    (hp : 0 < p) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    extendedDimension (positiveSpectralSubspace
      (sourceNormalizedTrial Ω ε p t a l ht hl r hr - 1)) ≤ count Ω p := by
  let R := frozenFrequencyRadius ε p t
  have hA : IsSelfAdjoint (sourceNormalizedTrial Ω ε p t a l ht hl r hr - 1) :=
    normalizedNumerator_sub_one_selfAdjoint
      (FrozenTrial.numerator_selfAdjoint _ _ _
        (regularizationWeight ε R).operator_selfAdjoint p t)
      (sourceDenominatorSquare ε R p t l r)
  exact (operatorPositiveIndex_eq_spectral_dimension _ hA).symm.le.trans
    (sourceNormalizedTrial_index_le_count Ω hfinite ε p t a l hp ht hl r hr)

end HighDimensionalNeumannPolya.ComplexNeumann
