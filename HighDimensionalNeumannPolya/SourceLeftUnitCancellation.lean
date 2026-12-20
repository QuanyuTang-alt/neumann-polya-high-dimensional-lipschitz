module

public import HighDimensionalNeumannPolya.SourceThreeWeightRightDefect

/-!
A complete left unit weight is expanded before estimating the actual
cancelled source words. The angular factor remains in the core word.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem uniform_source_left_unit_word_difference (ε : ℝ≥0) {T C : ℝ}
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
                          ∀ f : SupportedComplexSourceFactor ε t d,
                            f.factor.degree ≤ N → f.factor.bound ≤ C →
                              let A := (1 + f.symbol.operator volume) *
                                (sourceOriginalWord (positionProjection Ω) us -
                                  sourceOriginalWord (positionProjection Ω) vs)
                              IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                                Q * Real.exp (-sourceLayerWordRate ε * (j : ℝ)) *
                                  Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, D, h₀⟩ := uniform_source_extended_word_difference ε hT hC N L
  refine ⟨2 * Q, by positivity, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT us vs hul hvl hud hvd hub hvb hup hvp hfree j s hua hva
    f hf hfC
  have hempty : ∀ a : SupportedComplexSourceFactor ε t d,
      SourceWordPathFactor.multiplier a ∈ [] → a.factor.bound ≤ C := by simp
  have h00 := h₀ d hd Ω hfinite hpos t ht htT us vs hul hvl hud hvd hub hvb hup hvp
    hfree j s hua hva [] [] (by simp)
      (by simp only [sourceWordLayerDegree]; omega) hempty hempty
  have h10 := h₀ d hd Ω hfinite hpos t ht htT us vs hul hvl hud hvd hub hvb hup hvp
    hfree j s hua hva [.multiplier f] [] (by simp)
      (by simp only [sourceWordLayerDegree]; omega) (by
        intro a ha
        have he : a = f := by simpa only [List.mem_singleton,
          SourceWordPathFactor.multiplier.injEq] using ha
        subst a
        exact hfC) hempty
  dsimp only at h00 h10 ⊢
  simp only [sourceOriginalWord, mul_one, one_mul] at h00 h10
  rw [add_mul, one_mul]
  exact ⟨h00.1.add h10.1, ((hilbertSchmidtNorm_add_le h00.1 h10.1).trans
    (add_le_add h00.2 h10.2)).trans_eq (by ring)⟩

end HighDimensionalNeumannPolya
