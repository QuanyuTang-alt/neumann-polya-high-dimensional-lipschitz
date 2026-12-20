module

public import HighDimensionalNeumannPolya.SourceMixedPositionWords
public import HighDimensionalNeumannPolya.SourcePositionFiniteReconstruction

/-!
Uniform bounds for the entire complementary source word. Projection-only
words have zero right defect. The combined endpoint retains all scalar
factors, with degree and coefficient budgets independent of the domain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem sourceOriginalFreeProduct_projection_only {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceWordPathFactor ε t d))
    (hn : ∀ a, SourceWordPathFactor.multiplier a ∉ us) :
    sourceOriginalFreeProduct us = 1 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | multiplier a => exact False.elim (hn a List.mem_cons_self)
    | projection => exact ih (fun a ha => hn a (List.mem_cons_of_mem _ ha))

theorem sourceOriginalWord_projection_only {ε : ℝ≥0} {t : ℝ}
    (P : FreeL2 d →L[ℂ] FreeL2 d) (hP : P * P = P)
    (us : List (SourceWordPathFactor ε t d))
    (hn : ∀ a, SourceWordPathFactor.multiplier a ∉ us) :
    sourceOriginalWord P us = if us = [] then 1 else P := by
  classical
  induction us with
  | nil => simp only [sourceOriginalWord, ↓reduceIte]
  | cons u us ih =>
    cases u with
    | multiplier a => exact False.elim (hn a List.mem_cons_self)
    | projection =>
      rw [sourceOriginalWord, ih (fun a ha => hn a (List.mem_cons_of_mem _ ha))]
      by_cases he : us = [] <;> simp only [he, ↓reduceIte, mul_one, hP, List.cons_ne_nil]

theorem sourceOriginalRightDefect_projection_only {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (us : List (SourceWordPathFactor ε t d))
    (hp : SourceWordPathFactor.projection ∈ us)
    (hn : ∀ a, SourceWordPathFactor.multiplier a ∉ us) :
    sourceOriginalRightDefect Ω us = 0 := by
  have hne : us ≠ [] := by
    intro he
    rw [he] at hp
    exact List.not_mem_nil hp
  simp only [sourceOriginalRightDefect, sourceOriginalFreeProduct_projection_only us hn,
    sourceOriginalWord_projection_only _ (positionProjection_idempotent Ω) us hn,
    hne, ↓reduceIte, one_mul, sub_self]

theorem uniform_source_original_word_unmarked (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N L : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ us : List (SourceWordPathFactor ε t d), us.length ≤ L →
            sourceWordLayerDegree us ≤ N →
              (∀ a, SourceWordPathFactor.multiplier a ∈ us → a.factor.bound ≤ C) →
                SourceWordPathFactor.projection ∈ us →
                  IsHilbertSchmidt (sourceOriginalRightDefect Ω us) ∧
                    hilbertSchmidtNorm (sourceOriginalRightDefect Ω us) ≤
                      Q * Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, d₀, h₀⟩ := uniform_source_original_word_exponential ε hT hC N L
  refine ⟨Q, hQ, d₀, ?_⟩
  intro d hd Ω hfinite hpos t ht htT us hlen hdegree hb hp
  classical
  by_cases he : ∃ a, SourceWordPathFactor.multiplier a ∈ us
  · obtain ⟨a, ha⟩ := he
    have h := h₀ d hd Ω hfinite hpos t ht htT us hlen hdegree hb hp 0 ∅
      ⟨a, ha, complexPhysicalBandSupported_empty _, by simp⟩
    simpa only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one,
      sourceProjectionHeatBudget, relativeHeatMass] using h
  · have hn : ∀ a, SourceWordPathFactor.multiplier a ∉ us := by
      intro a ha
      exact he ⟨a, ha⟩
    rw [sourceOriginalRightDefect_projection_only Ω us hp hn]
    refine ⟨isHilbertSchmidt_zero, ?_⟩
    simpa only [hilbertSchmidtNorm, hilbertSchmidtSq_zero, ENNReal.toReal_zero, Real.sqrt_zero]
      using mul_nonneg hQ (Real.sqrt_nonneg (relativeHeatMass Ω hfinite))

theorem sourceOriginalWordFactors_length {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceWordPathFactor ε t d)) :
    (sourceOriginalWordFactors us).length = sourceWordMultiplierCount us := by
  induction us with
  | nil => rfl
  | cons u us ih => cases u <;> simp only [sourceOriginalWordFactors,
      sourceWordMultiplierCount, List.length_cons, ih]

theorem sourceOriginalWordFactors_degree_le {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceWordPathFactor ε t d)) :
    complexSourceWordDegree ((sourceOriginalWordFactors us).map
      SupportedComplexSourceFactor.factor) ≤ sourceWordLayerDegree us := by
  induction us with
  | nil => exact le_rfl
  | cons u us ih =>
    cases u <;> simp only [sourceOriginalWordFactors, sourceWordLayerDegree,
      List.map_cons, complexSourceWordDegree] <;> omega

theorem sourceOriginalRightEndpoint_degree_le {ε : ℝ≥0} {t : ℝ}
    (b : SupportedComplexSourceFactor ε t d) (us : List (SourceWordPathFactor ε t d)) :
    (sourceOriginalRightEndpoint b us).factor.degree ≤
      b.factor.degree + sourceWordLayerDegree us := by
  exact Nat.add_le_add_left (sourceOriginalWordFactors_degree_le us) b.factor.degree

theorem sourceOriginalRightEndpoint_bound_le {ε : ℝ≥0} {t C : ℝ}
    (hC : 1 ≤ C) (b : SupportedComplexSourceFactor ε t d)
    (hb : b.factor.bound ≤ C) (us : List (SourceWordPathFactor ε t d))
    (hu : ∀ a, SourceWordPathFactor.multiplier a ∈ us → a.factor.bound ≤ C)
    (L : ℕ) (hlen : us.length ≤ L) :
    (sourceOriginalRightEndpoint b us).factor.bound ≤ (2 * C) ^ (L + 1) := by
  apply (complexSourceWordBound_le_pow hC _ (by
    intro a ha
    rcases List.mem_cons.mp ha with he | ht
    · subst a
      exact hb
    · obtain ⟨v, hv, hva⟩ := List.mem_map.mp ht
      rw [← hva]
      exact hu v ((mem_sourceOriginalWordFactors v us).mp hv))).trans
  apply pow_le_pow_right₀ (by linarith : 1 ≤ 2 * C)
  simp only [List.length_cons, List.length_map, sourceOriginalWordFactors_length]
  exact Nat.add_le_add_right ((sourceWordMultiplierCount_le_length us).trans hlen) 1

theorem sourceOriginalRightEndpoint_band_right {ε : ℝ≥0} {t : ℝ}
    (b : SupportedComplexSourceFactor ε t d) (us : List (SourceWordPathFactor ε t d))
    (s : Finset (Fin d)) (hb : ComplexPhysicalBandSupported s b.factor.value) :
    ComplexPhysicalBandSupported s (sourceOriginalRightEndpoint b us).factor.value :=
  complexSourceWordValue_bandSupported List.mem_cons_self hb

end HighDimensionalNeumannPolya
