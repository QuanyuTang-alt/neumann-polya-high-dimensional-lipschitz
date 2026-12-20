module

public import HighDimensionalNeumannPolya.SourceConjugateColumns

/-!
Literal scalar cancellation in two complete original source words.
The same free multiplier cancels before any Hilbert--Schmidt norm is
taken. Prefixes and suffixes preserve this cancellation and the angular
restriction in the core word.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem sourceOriginalWord_append {ε : ℝ≥0} {t : ℝ}
    (P : FreeL2 d →L[ℂ] FreeL2 d) (us vs : List (SourceWordPathFactor ε t d)) :
    sourceOriginalWord P (us ++ vs) = sourceOriginalWord P us * sourceOriginalWord P vs := by
  induction us with
  | nil => simp only [List.nil_append, sourceOriginalWord, one_mul]
  | cons u us ih =>
    cases u <;> simp only [List.cons_append, sourceOriginalWord, ih, mul_assoc]

theorem sourceOriginalFreeProduct_append {ε : ℝ≥0} {t : ℝ}
    (us vs : List (SourceWordPathFactor ε t d)) :
    sourceOriginalFreeProduct (us ++ vs) = sourceOriginalFreeProduct us * sourceOriginalFreeProduct vs := by
  induction us with
  | nil => simp only [List.nil_append, sourceOriginalFreeProduct, one_mul]
  | cons u us ih =>
    cases u <;> simp only [List.cons_append, sourceOriginalFreeProduct, ih, mul_assoc]

theorem sourceWordLayerDegree_append {ε : ℝ≥0} {t : ℝ}
    (us vs : List (SourceWordPathFactor ε t d)) :
    sourceWordLayerDegree (us ++ vs) = sourceWordLayerDegree us + sourceWordLayerDegree vs := by
  induction us with
  | nil => simp only [List.nil_append, sourceWordLayerDegree, zero_add]
  | cons u us ih =>
    cases u <;> simp only [List.cons_append, sourceWordLayerDegree, ih, Nat.add_assoc]

theorem sourceOriginalWord_difference_eq_defects {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (us vs : List (SourceWordPathFactor ε t d))
    (hfree : sourceOriginalFreeProduct us = sourceOriginalFreeProduct vs) :
    sourceOriginalWord (positionProjection Ω) us - sourceOriginalWord (positionProjection Ω) vs =
      sourceOriginalRightDefect Ω us - sourceOriginalRightDefect Ω vs := by
  simp only [sourceOriginalRightDefect, hfree]
  abel

theorem uniform_source_original_word_difference (ε : ℝ≥0) {T C : ℝ}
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
                          let A := sourceOriginalWord (positionProjection Ω) us -
                            sourceOriginalWord (positionProjection Ω) vs
                          IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                            Q * Real.exp (-sourceLayerWordRate ε * (j : ℝ)) *
                              Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, D, h₀⟩ := uniform_source_original_word_exponential ε hT hC N L
  refine ⟨2 * Q, by positivity, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT us vs hul hvl hud hvd hub hvb hup hvp hfree j s hua hva
  have hu := h₀ d hd Ω hfinite hpos t ht htT us hul hud hub hup j s hua
  have hv := h₀ d hd Ω hfinite hpos t ht htT vs hvl hvd hvb hvp j s hva
  dsimp only
  rw [sourceOriginalWord_difference_eq_defects Ω us vs hfree]
  exact ⟨hu.1.sub hv.1, ((hilbertSchmidtNorm_sub_le hu.1 hv.1).trans
    (add_le_add hu.2 hv.2)).trans_eq (by
      unfold sourceProjectionHeatBudget relativeHeatMass
      ring)⟩

theorem uniform_source_extended_word_difference (ε : ℝ≥0) {T C : ℝ}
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
                        ∀ before after : List (SourceWordPathFactor ε t d),
                          before.length + after.length ≤ 2 →
                            sourceWordLayerDegree before + sourceWordLayerDegree after ≤ 2 * (N + 1) →
                              (∀ a, SourceWordPathFactor.multiplier a ∈ before →
                                a.factor.bound ≤ C) →
                              (∀ a, SourceWordPathFactor.multiplier a ∈ after →
                                a.factor.bound ≤ C) →
                              let A := sourceOriginalWord (positionProjection Ω) before *
                                (sourceOriginalWord (positionProjection Ω) us -
                                  sourceOriginalWord (positionProjection Ω) vs) *
                                  sourceOriginalWord (positionProjection Ω) after
                              IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                                Q * Real.exp (-sourceLayerWordRate ε * (j : ℝ)) *
                                  Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, D, h₀⟩ :=
    uniform_source_original_word_difference ε hT hC (3 * N + 2) (L + 2)
  refine ⟨Q, hQ, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT us vs hul hvl hud hvd hub hvb hup hvp hfree j s hua hva
    before after hlen hdegree hbefore hafter
  have hlen' (ws : List (SourceWordPathFactor ε t d)) (hw : ws.length ≤ L) :
      (before ++ ws ++ after).length ≤ L + 2 := by simp only [List.length_append]; omega
  have hdegree' (ws : List (SourceWordPathFactor ε t d)) (hw : sourceWordLayerDegree ws ≤ N) :
      sourceWordLayerDegree (before ++ ws ++ after) ≤ 3 * N + 2 := by
    simp only [sourceWordLayerDegree_append]
    omega
  have hbound (ws : List (SourceWordPathFactor ε t d))
      (hw : ∀ a, SourceWordPathFactor.multiplier a ∈ ws → a.factor.bound ≤ C) :
      ∀ a, SourceWordPathFactor.multiplier a ∈ before ++ ws ++ after → a.factor.bound ≤ C := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact hbefore a ha
      · exact hw a ha
    · exact hafter a ha
  have hmem (ws : List (SourceWordPathFactor ε t d)) (u : SourceWordPathFactor ε t d) (hu : u ∈ ws) :
      u ∈ before ++ ws ++ after :=
    List.mem_append_left _ (List.mem_append_right _ hu)
  have hang (ws : List (SourceWordPathFactor ε t d))
      (hw : ∃ a, SourceWordPathFactor.multiplier a ∈ ws ∧
        ComplexPhysicalBandSupported s a.factor.value ∧ j ≤ s.card) :
      ∃ a, SourceWordPathFactor.multiplier a ∈ before ++ ws ++ after ∧
        ComplexPhysicalBandSupported s a.factor.value ∧ j ≤ s.card := by
    obtain ⟨a, ha, hs, hj⟩ := hw
    exact ⟨a, hmem ws _ ha, hs, hj⟩
  have he : sourceOriginalFreeProduct (before ++ us ++ after) =
      sourceOriginalFreeProduct (before ++ vs ++ after) := by
    simp only [sourceOriginalFreeProduct_append, hfree]
  have h := h₀ d hd Ω hfinite hpos t ht htT (before ++ us ++ after) (before ++ vs ++ after)
    (hlen' us hul) (hlen' vs hvl) (hdegree' us hud) (hdegree' vs hvd)
    (hbound us hub) (hbound vs hvb) (hmem us _ hup) (hmem vs _ hvp) he j s
    (hang us hua) (hang vs hva)
  dsimp only at h ⊢
  simp only [sourceOriginalWord_append] at h
  simp only [mul_sub, sub_mul]
  exact h

end HighDimensionalNeumannPolya
