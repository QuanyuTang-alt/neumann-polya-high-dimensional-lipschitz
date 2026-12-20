module

public import HighDimensionalNeumannPolya.SourcePositionOperators

/-!
Uniform heat-loss and Hilbert--Schmidt estimates for the actual complex
source layer operators. Constants and dimension thresholds precede all
domains, endpoints, angular bands, layer indices, and damping times.
The error estimate keeps its tau²/4 gain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_complex_source_layer_position_operators (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) (k : PositionKernelKind) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → ∀ f g : Point d → ℂ,
            ∀ hsf : ComplexPhysicalSourceSupported ε t f,
              ∀ hsg : ComplexPhysicalSourceSupported ε t g,
                ∀ hf : ContDiff ℝ 1 f, ∀ hg : ContDiff ℝ 1 g,
                  ComplexSourcePolynomialControl ε t N C f →
                    ComplexSourcePolynomialControl ε t M D g →
                      ∀ s u : Finset (Fin d),
                        ComplexPhysicalBandSupported s f → ComplexPhysicalBandSupported u g →
                          ∀ n m : ℕ, ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                            let A := complexSourcePositionOperator Ω hτ
                              (contDiff_physicalComplexSourceLayerPiece t n hf)
                              (contDiff_physicalComplexSourceLayerPiece t m hg)
                              (hsf.layerPiece n) (hsg.layerPiece m) k
                            IsHilbertSchmidt A ∧ hilbertSchmidtSq A ≤
                              ENNReal.ofReal (k.amplitude τ ^ 2 * C ^ 2 * D ^ 2 *
                                ((n : ℝ) + 3) ^ (2 * N) * ((m : ℝ) + 3) ^ (2 * M) * K *
                                  Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
                                    (max s.card u.card : ℕ) / 64) * relativeHeatMass Ω hfinite) := by
  obtain ⟨K, hK, D₀, hD₀, h₀⟩ := uniform_complex_source_layer_position_profiles ε hT N M k
  refine ⟨K, hK, D₀, hD₀, ?_⟩
  intro d hd Ω hfinite hpos t ht htT C D hC hD f g hsf hsg hf hg hc hd' s u hs hu n m τ hτ
  dsimp only
  have h := h₀ d hd Ω hfinite hpos t ht htT C D hC hD f g hsf hsg hf hg hc hd' s u hs hu n m τ hτ
  rw [← complexSourcePositionOperator_hilbertSchmidtSq_eq Ω hfinite hτ
    (contDiff_physicalComplexSourceLayerPiece t n hf)
    (contDiff_physicalComplexSourceLayerPiece t m hg) (hsf.layerPiece n) (hsg.layerPiece m)] at h
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top, h⟩

end HighDimensionalNeumannPolya
