module

public import HighDimensionalNeumannPolya.SourceScalarCancellation

/-!
Both complete unit weights are expanded before the source word is
estimated. Every one of the four terms is an actual extended word
difference with exactly cancelled free multiplier.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem uniform_source_unit_weighted_word_difference (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N L : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ us vs : List (SourceWordPathFactor ε t d), us.length ≤ L → vs.length ≤ L →
            sourceWordLayerDegree us ≤ N → sourceWordLayerDegree vs ≤ N →
              (∀ a, SourceWordPathFactor.multiplier a ∈ us → a.factor.bound ≤ C) →
                (∀ a, SourceWordPathFactor.multiplier a ∈ vs → a.factor.bound ≤ C) →
                  SourceWordPathFactor.projection ∈ us → SourceWordPathFactor.projection ∈ vs →
                    sourceOriginalFreeProduct us = sourceOriginalFreeProduct vs →
                      ∀ j : ℕ, ∀ s : Finset (Fin d),
                        (∃ a, SourceWordPathFactor.multiplier a ∈ us ∧
                          ComplexPhysicalBandSupported s a.factor.value ∧ j ≤ s.card) →
                        (∃ a, SourceWordPathFactor.multiplier a ∈ vs ∧
                          ComplexPhysicalBandSupported s a.factor.value ∧ j ≤ s.card) →
                          ∀ f v : SupportedComplexSourceFactor ε t d,
                            f.factor.degree ≤ N → v.factor.degree ≤ N →
                              f.factor.bound ≤ C → v.factor.bound ≤ C →
                                let A := (1 + f.symbol.operator volume) *
                                  (sourceOriginalWord (positionProjection Ω) us -
                                    sourceOriginalWord (positionProjection Ω) vs) *
                                      (1 + v.symbol.operator volume)
                                IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                                  Q * Real.exp (-sourceLayerWordRate ε * (j : ℝ)) *
                                    Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, D, h₀⟩ := uniform_source_extended_word_difference ε hT hC N L
  refine ⟨4 * Q, by positivity, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT us vs hul hvl hud hvd hub hvb hup hvp hfree j s hua hva
    f v hf hv hfC hvC
  have hsingle (a : SupportedComplexSourceFactor ε t d) (haC : a.factor.bound ≤ C) :
      ∀ b, SourceWordPathFactor.multiplier b ∈ [SourceWordPathFactor.multiplier a] →
        b.factor.bound ≤ C := by
    intro b hb
    have he : b = a := by simpa only [List.mem_singleton,
      SourceWordPathFactor.multiplier.injEq] using hb
    subst b
    exact haC
  have hempty : ∀ a : SupportedComplexSourceFactor ε t d,
      SourceWordPathFactor.multiplier a ∈ [] → a.factor.bound ≤ C := by simp
  have h00 := h₀ d hd Ω hfinite hpos t ht htT us vs hul hvl hud hvd hub hvb hup hvp
    hfree j s hua hva [] [] (by simp)
      (by simp only [sourceWordLayerDegree]; omega) hempty hempty
  have h10 := h₀ d hd Ω hfinite hpos t ht htT us vs hul hvl hud hvd hub hvb hup hvp
    hfree j s hua hva [.multiplier f] [] (by simp)
      (by simp only [sourceWordLayerDegree]; omega) (hsingle f hfC) hempty
  have h01 := h₀ d hd Ω hfinite hpos t ht htT us vs hul hvl hud hvd hub hvb hup hvp
    hfree j s hua hva [] [.multiplier v] (by simp)
      (by simp only [sourceWordLayerDegree]; omega) hempty (hsingle v hvC)
  have h11 := h₀ d hd Ω hfinite hpos t ht htT us vs hul hvl hud hvd hub hvb hup hvp
    hfree j s hua hva [.multiplier f] [.multiplier v] (by simp)
      (by simp only [sourceWordLayerDegree]; omega) (hsingle f hfC) (hsingle v hvC)
  dsimp only at h00 h10 h01 h11 ⊢
  simp only [sourceOriginalWord, mul_one, one_mul] at h00 h10 h01 h11
  let A := sourceOriginalWord (positionProjection Ω) us - sourceOriginalWord (positionProjection Ω) vs
  have he : (1 + f.symbol.operator volume) * A * (1 + v.symbol.operator volume) =
      (A + f.symbol.operator volume * A) +
        (A * v.symbol.operator volume + f.symbol.operator volume * A * v.symbol.operator volume) := by
    noncomm_ring
  rw [he]
  refine ⟨(h00.1.add h10.1).add (h01.1.add h11.1), ?_⟩
  apply (hilbertSchmidtNorm_add_le (h00.1.add h10.1) (h01.1.add h11.1)).trans
  apply (add_le_add (hilbertSchmidtNorm_add_le h00.1 h10.1)
    (hilbertSchmidtNorm_add_le h01.1 h11.1)).trans
  exact (add_le_add (add_le_add h00.2 h10.2) (add_le_add h01.2 h11.2)).trans_eq (by ring)

end HighDimensionalNeumannPolya
