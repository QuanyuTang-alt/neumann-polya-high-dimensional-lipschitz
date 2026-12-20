module

public import HighDimensionalNeumannPolya.SpatialCutoffFrozenTrial
public import HighDimensionalNeumannPolya.SourceDenominatorNormalization

/-!
Normalization of the actual cutoff coefficient numerator by the strictly
positive penalized denominator square. The strict index above one is
bounded by the actual Neumann count, including infinite counts.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def sourceSpatialCutoffNormalizedTrial (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (ε : ℝ≥0) (p t a l : ℝ) (r : Point d) :
    frequencySpace (d := d) (frozenFrequencyRadius ε p t) →L[ℂ]
      frequencySpace (d := d) (frozenFrequencyRadius ε p t) :=
  let R := frozenFrequencyRadius ε p t
  normalizedNumerator
    (spatialCutoffFrozenNumerator hf hL R (cutoffRootWeight ε p t a R)
      (regularizationWeight ε R) p t)
    (sourceDenominatorSquare ε R p t l r)

theorem sourceSpatialCutoffNormalizedTrial_selfAdjoint
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ε : ℝ≥0) (p t a l : ℝ) (r : Point d) :
    IsSelfAdjoint (sourceSpatialCutoffNormalizedTrial hf hL ε p t a l r) :=
  normalizedNumerator_selfAdjoint (spatialCutoffFrozenNumerator_selfAdjoint hf hL _ _ _ p t) _

theorem sourceSpatialCutoffNormalizedTrial_index_le_count
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (p t a l : ℝ) (hp : 0 < p) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    operatorPositiveIndex (sourceSpatialCutoffNormalizedTrial hf hL ε p t a l r - 1) ≤
      count Ω p := by
  let R := frozenFrequencyRadius ε p t
  let Z := spatialCutoffFrozenNumerator hf hL R (cutoffRootWeight ε p t a R)
    (regularizationWeight ε R) p t
  let B := sourceDenominatorSquare ε R p t l r
  have hn := normalizedNumerator_index_le Z B
    (sourceDenominatorSquare_strictlyPositive ε R p t l ht hl r hr)
  have he : Z - B =
      Z - frozenDenominator R (regularizationWeight ε R) t r *
        frozenDenominator R (regularizationWeight ε R) t r -
          (l : ℂ) • (centralCutoffWeight (d := d) p R).operator :=
    sub_add_eq_sub_sub Z _ _
  exact hn.trans ((congrArg operatorPositiveIndex he).le.trans
    (spatialCutoffFrozen_index_le_count hf hL hfinite R _ _ _ p t l hp hl
      (fun ξ => FrozenTrial.centralCutoff_nonneg _) r))

theorem sourceSpatialCutoffNormalizedTrial_spectralDimension_le_count
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (p t a l : ℝ) (hp : 0 < p) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    extendedDimension (positiveSpectralSubspace
      (sourceSpatialCutoffNormalizedTrial hf hL ε p t a l r - 1)) ≤ count Ω p := by
  have hA : IsSelfAdjoint (sourceSpatialCutoffNormalizedTrial hf hL ε p t a l r - 1) :=
    normalizedNumerator_sub_one_selfAdjoint
      (spatialCutoffFrozenNumerator_selfAdjoint hf hL _ _ _ p t) _
  exact (operatorPositiveIndex_eq_spectral_dimension _ hA).symm.le.trans
    (sourceSpatialCutoffNormalizedTrial_index_le_count hf hL hfinite ε p t a l hp ht hl r hr)

end HighDimensionalNeumannPolya
