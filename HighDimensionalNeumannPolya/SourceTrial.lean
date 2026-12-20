module

public import HighDimensionalNeumannPolya.FrozenClassical

/-!
The source trial inequality and its exact classical volume, with all
weights realized as actual Fourier multipliers. These are preparatory
trial estimates, not the high-dimensional Neumann lower count.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def sourceTrialOperator (Ω : Opens (Point d)) (ε : ℝ≥0) (p t a l : ℝ) (r : Point d) :
    frequencySpace (d := d) (frozenFrequencyRadius ε p t) →L[ℂ]
      frequencySpace (d := d) (frozenFrequencyRadius ε p t) :=
  let R := frozenFrequencyRadius ε p t
  penalizedFrozen Ω R (cutoffRootWeight ε p t a R)
    (regularizationWeight ε R) (centralCutoffWeight p R) p t l r

theorem sourceTrialOperator_selfAdjoint (Ω : Opens (Point d)) (ε : ℝ≥0)
    (p t a l : ℝ) (r : Point d) :
    IsSelfAdjoint (sourceTrialOperator Ω ε p t a l r) :=
  penalizedFrozen_selfAdjoint Ω (frozenFrequencyRadius ε p t)
    (cutoffRootWeight ε p t a _) (regularizationWeight ε _)
      (centralCutoffWeight p _) p t l r

theorem sourceTrialOperator_eq_source (Ω : Opens (Point d)) (ε : ℝ≥0)
    (p t a l : ℝ) (r : Point d) :
    sourceTrialOperator Ω ε p t a l r =
      let R := frozenFrequencyRadius ε p t
      FrozenTrial.sourceNumerator (coefficientRestriction Ω R)
        (cutoffRootWeight (d := d) ε p t a R).operator
        (regularizationWeight (d := d) ε R).operator
          (momentum R) p t -
        frozenDenominator R (regularizationWeight ε R) t r *
          frozenDenominator R (regularizationWeight ε R) t r -
        (l : ℂ) • (centralCutoffWeight (d := d) p R).operator := by
  dsimp only
  rw [source_frozenNumerator_eq]
  rfl

theorem source_trial_index_le_count (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (p t a l : ℝ)
    (hp : 0 < p) (hl : 0 ≤ l) (r : Point d) :
    operatorPositiveIndex (sourceTrialOperator Ω ε p t a l r) ≤ count Ω p :=
  penalized_frozen_index_le_count Ω hfinite (frozenFrequencyRadius ε p t)
    (cutoffRootWeight ε p t a _) (regularizationWeight ε _)
    (centralCutoffWeight p _) p t l hp hl
      (fun ξ => FrozenTrial.centralCutoff_nonneg (‖physicalMomentum ξ‖ ^ 2 / p)) r

theorem source_trial_at_halfDimension (hd : 16 ≤ d) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hε : (ε : ℝ) ≤ 1 / 1000)
    (t a l : ℝ) (ha : 0 < a) (hat : a ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let p := (d : ℝ) / 2
    operatorPositiveIndex (sourceTrialOperator Ω ε p t a l r) ≤ count Ω p ∧
      domainVolume (Ω : Set (Point d)) *
        volume.real {ξ : Point d | (frozenDSymbol ε t r ξ) ^ 2 +
          l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p) <
            FrozenTrial.cutoffM a (frozenXSymbol ε p t ξ)} =
              weyl d (domainVolume (Ω : Set (Point d))) p := by
  have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hp : 8 ≤ (d : ℝ) / 2 := by
    have hdc : (16 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hdc]
  have hp0 : 0 < (d : ℝ) / 2 := lt_of_lt_of_le (by norm_num) hp
  have hpε : 256 * (ε : ℝ) ^ 2 ≤ (d : ℝ) / 2 := by
    nlinarith only [hp, hε, ε.coe_nonneg]
  exact ⟨source_trial_index_le_count Ω hfinite ε _ t a l hp0 hl r,
    classical_volume_eq_weyl hdpos ε r _ hp hpε ha hat hl hl2 hr⟩

end HighDimensionalNeumannPolya.ComplexNeumann
