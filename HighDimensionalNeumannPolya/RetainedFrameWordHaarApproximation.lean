module

public import HighDimensionalNeumannPolya.RetainedFrameWordApproximation

/-!
The full retained-word error is genuinely Haar integrable, with integral
of its norm at most eta K B. The same K and dimension threshold work for
every positive accuracy.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem retainedFrameWord_haar_relativeTrace_approximation_with_C1 {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η →
      ∃ ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X],
      (∀ s, retainedCoefficientC1Error a δ s.radiusParameter s.powers
        s.radial s.angular s.parameter (ps s).1 (ps s).2 η) ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      let error := retainedFrameWordTraceError Ω ε ha hδ t r τ hτ xs ps
      (∀ U, ‖error U‖ ≤ η * K * relativeHeatMass Ω hfinite) ∧
        Integrable error (frameAverage d) ∧
        (∫ U, ‖error U‖ ∂frameAverage d) ≤ η * K * relativeHeatMass Ω hfinite ∧
        ‖∫ U, error U ∂frameAverage d‖ ≤ η * K * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, d₀, happrox⟩ :=
    retainedFrameWord_relativeTrace_approximation_with_C1 ha hδ ε xs hn τ hτ
  refine ⟨K, hK, max 4 d₀, ?_⟩
  intro η hη
  let η' : ℝ≥0 := min η 1
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hη'1 : η' ≤ 1 := min_le_right _ _
  have hη'η : (η' : ℝ) ≤ η := by exact_mod_cast min_le_left η (1 : ℝ≥0)
  obtain ⟨ps, hC1, hpoint⟩ := happrox η' hη' hη'1
  refine ⟨ps, fun s => (hC1 s).mono hη'η, ?_⟩
  intro d hd Ω hfinite hpos t r hr
  let error := retainedFrameWordTraceError Ω ε ha hδ t r τ hτ xs ps
  have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
  have hdd : d₀ ≤ d := (le_max_right _ _).trans hd
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have hp : ∀ U, ‖error U‖ ≤ η * K * relativeHeatMass Ω hfinite := by
    intro U
    exact (hpoint d hdd Ω hfinite hpos t r hr U).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη'η hK) hB)
  have hm := retainedFrameWordTraceError_aestronglyMeasurable Ω hfinite ε ha hδ t r τ hτ xs hn ps
  have hi : Integrable error (frameAverage d) :=
    (integrable_const (η * K * relativeHeatMass Ω hfinite)).mono' hm
      (Filter.Eventually.of_forall hp)
  have h := integral_mono hi.norm (integrable_const _) hp
  have hb : (∫ U, ‖error U‖ ∂frameAverage d) ≤ η * K * relativeHeatMass Ω hfinite := by
    simpa only [integral_const, probReal_univ, one_smul] using h
  exact ⟨hp, hi, hb, (norm_integral_le_integral_norm error).trans hb⟩

theorem retainedFrameWord_haar_relativeTrace_approximation {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η →
      ∃ ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X],
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      let error := retainedFrameWordTraceError Ω ε ha hδ t r τ hτ xs ps
      (∀ U, ‖error U‖ ≤ η * K * relativeHeatMass Ω hfinite) ∧
        Integrable error (frameAverage d) ∧
        (∫ U, ‖error U‖ ∂frameAverage d) ≤ η * K * relativeHeatMass Ω hfinite ∧
        ‖∫ U, error U ∂frameAverage d‖ ≤ η * K * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, D, h⟩ :=
    retainedFrameWord_haar_relativeTrace_approximation_with_C1 ha hδ ε xs hn τ hτ
  refine ⟨K, hK, D, ?_⟩
  intro η hη
  obtain ⟨ps, _, hb⟩ := h η hη
  exact ⟨ps, hb⟩

end HighDimensionalNeumannPolya
