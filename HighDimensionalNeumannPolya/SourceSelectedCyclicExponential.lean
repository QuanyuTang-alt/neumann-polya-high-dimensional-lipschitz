module

public import HighDimensionalNeumannPolya.SourceCyclicPolynomialBounds
public import HighDimensionalNeumannPolya.SelectedLayerExponential

/-!
Exponential trace error for an actual selected layer in a cyclic
source word. The cyclic-prefix budget is replaced by a uniform
polynomial majorant and absorbed into the selected layer decay.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceCyclicTraceError {ε : ℝ≥0} {t : ℝ} (Ω : Opens (Point d))
    (as : List (SupportedComplexSourceFactor ε t d)) : ℂ :=
  operatorTrace (sourceProjectionWord Ω as) -
    (domainVolume (Ω : Set (Point d)) : ℂ) *
      ∫ ξ, complexSourceWordValue (as.map SupportedComplexSourceFactor.factor)
        (physicalMomentum ξ)

theorem uniform_source_selected_cyclic_exponential (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N L : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ K : ℝ≥0, ∃ d₀ : ℕ, ∃ h₀ : 2 ≤ d₀,
      ∀ d : ℕ, ∀ hd : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
            ∀ a : SupportedComplexSourceFactor ε t d, a.factor.bound ≤ C →
              ∀ n M j : ℕ,
                ∀ before after : List (SupportedComplexSourceFactor ε t d × ℕ),
                  before.length + after.length ≤ L →
                    (∀ u ∈ before, sourceLayerPairBounded C N M u) →
                      (∀ u ∈ after, sourceLayerPairBounded C N M u) →
                        let bs := sourceLayerProjectionFactors ε K (h₀.trans hd) before
                        let cs := sourceLayerProjectionFactors ε K (h₀.trans hd) after
                        (a.layer n).factor.degree + complexSourceWordDegree
                          (((cs ++ bs).map SourceProjectionFactor.source).map
                            SupportedComplexSourceFactor.factor) ≤ N →
                          ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                            ((n = M ∧ j ≤ M) ∨ (M ≤ j ∧ j ≤ s.card)) →
                              let original := bs.map SourceProjectionFactor.source ++
                                a.layer n :: cs.map SourceProjectionFactor.source
                              IsTraceClass (sourceProjectionWord Ω original) ∧
                                ‖sourceCyclicTraceError Ω original‖ ≤
                                  Q * Real.exp (-sourceLayerWordRate ε *
                                    ((M : ℝ) + (j : ℝ))) *
                                      sourceProjectionHeatBudget Ω hfinite := by
  obtain ⟨K, Kmarked, D, h₂, hD⟩ := uniform_source_layer_cyclic_words ε hT N
  obtain ⟨Q, hQ, hgain⟩ := selectedLayer_polynomial_gain ε Kmarked
    (sourceCyclicPolynomialBudget_polynomial ε K C N L)
  refine ⟨Q, hQ, K, D, h₂, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a ha n M j before after hlen hb hc
  dsimp only
  intro hN s hs hselect
  have h := hD d hd Ω hfinite hpos t ht htT (a.layer n) before after hN
    s (hs.layerPiece n) ((n : ℝ) - 1) (a.factor.layer_lowerSupported a.source n)
  let bs := sourceLayerProjectionFactors ε K (h₂.trans hd) before
  let cs := sourceLayerProjectionFactors ε K (h₂.trans hd) after
  change IsTraceClass (sourceProjectionWord Ω
    (bs.map SourceProjectionFactor.source ++ a.layer n :: cs.map SourceProjectionFactor.source)) ∧
      ‖sourceCyclicTraceError Ω
        (bs.map SourceProjectionFactor.source ++ a.layer n :: cs.map SourceProjectionFactor.source)‖ ≤
        Real.sqrt ((Kmarked : ℝ) *
          Real.exp (-(fullWeightExponent ε) * ((n : ℝ) - 1) - (s.card : ℝ) / 32)) *
            prefixTraceBudget (fun n _ => n + 1)
              (fun k => complexSourceWordBound
                (sourcePrefixFactors (a.layer n)
                  ((cs ++ bs).map SourceProjectionFactor.source) k))
              (fun u => u.budgeted.letter) 0 (cs ++ bs) *
                sourceProjectionHeatBudget Ω hfinite at h
  have hlen' : (after ++ before).length ≤ L := by
    rw [List.length_append]
    omega
  have hb' : ∀ u ∈ after ++ before, sourceLayerPairBounded C N M u := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hc u hu
    · exact hb u hu
  have hbudget := sourceCyclicTraceBudget_le ε K hC N L M (h₂.trans hd)
    a ha n (after ++ before) hlen' hb'
  dsimp only at hbudget
  rw [sourceLayerProjectionFactors_append] at hbudget
  have hgain' := hgain n M j s.card hselect
  rw [abs_of_nonneg (sourceCyclicPolynomialBudget_nonneg ε K hC (Nat.cast_nonneg M) N L)]
    at hgain'
  refine ⟨h.1, h.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbudget (Real.sqrt_nonneg _))
      (sourceProjectionHeatBudget_nonneg Ω hfinite)).trans
        (mul_le_mul_of_nonneg_right hgain' (sourceProjectionHeatBudget_nonneg Ω hfinite))

end HighDimensionalNeumannPolya
