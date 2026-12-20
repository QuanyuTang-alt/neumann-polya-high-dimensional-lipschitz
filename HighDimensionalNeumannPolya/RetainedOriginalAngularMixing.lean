module

public import HighDimensionalNeumannPolya.FrozenRetainedWordApproximation
public import HighDimensionalNeumannPolya.RetainedFullAngularFrozenApproximation

/-!
Removal of the common coefficient polynomial approximation on both
sides of angular mixing. Both integrals are of the actual original
retained coefficients, with no polynomial collection in the conclusion.
The dimension threshold precedes every domain and physical parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_retainedFullWord_originalAngularMixing {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      let original (U : OrthogonalFrame d) :=
        scalarSourceRelativeTrace Ω τ hτ xs
          (fun s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind
      let frozen (y : Point d) :=
        scalarSourceRelativeTrace Ω τ hτ xs
          (fun s => s.frozenOriginalSymbol ε ha hδ t r y) RetainedFrameCoefficient.kind
      Integrable original (frameAverage d) ∧
        Integrable frozen (relativeGaussian d) ∧
        ‖(∫ U, original U ∂frameAverage d) - (∫ y, frozen y ∂relativeGaussian d)‖ ≤
          η * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, DF, hF⟩ := frozenRetainedWord_gaussian_relativeTrace_approximation
    ha hδ xs hn τ hτ
  have hK1 : 0 < K + 1 := by linarith only [hK]
  let ζ : ℝ≥0 := ⟨min 1 (η / (2 * (K + 1))),
    (lt_min (by norm_num) (div_pos hη (mul_pos (by norm_num) hK1))).le⟩
  have hζ : 0 < ζ := lt_min (by norm_num) (div_pos hη (mul_pos (by norm_num) hK1))
  have hζ1 : ζ ≤ 1 := by exact_mod_cast min_le_left (1 : ℝ) _
  have hζK : (ζ : ℝ) * K ≤ η / 2 := by
    calc
      _ ≤ (η / (2 * (K + 1))) * K :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hK
      _ ≤ (η / (2 * (K + 1))) * (K + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = η / 2 := by field_simp
  obtain ⟨ps, hC1, DA, hA⟩ :=
    retainedFullWord_angular_frozenGaussian_approximation_with_C1 ha hδ ε xs hn τ hτ
      (half_pos hη) (by exact_mod_cast hζ : 0 < (ζ : ℝ))
  refine ⟨max 4 (max DF DA), ?_⟩
  intro d hd Ω hfinite hpos t r hr
  let original (U : OrthogonalFrame d) :=
    scalarSourceRelativeTrace Ω τ hτ xs
      (fun s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind
  let frozen (y : Point d) :=
    scalarSourceRelativeTrace Ω τ hτ xs
      (fun s => s.frozenOriginalSymbol ε ha hδ t r y) RetainedFrameCoefficient.kind
  let finite (y : Point d) :=
    scalarSourceRelativeTrace Ω τ hτ xs
      (fun s => s.frozenApproximationSymbol ε t r y (ps s).1 (ps s).2)
      RetainedFrameCoefficient.kind
  have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
  have hdF : DF ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hdA : DA ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have ha := hA d hdA Ω hfinite hpos t r hr
  have hf := hF ζ hζ hζ1 ps hC1 d hdF Ω hfinite hpos ε t r
  have hfiniteInt : Integrable finite (relativeGaussian d) := ha.2.1
  have herrorInt : Integrable (fun y => finite y - frozen y) (relativeGaussian d) := hf.2.1
  have hfrozenInt : Integrable frozen (relativeGaussian d) :=
    (hfiniteInt.sub herrorInt).congr (Filter.Eventually.of_forall fun y => by
      change finite y - (finite y - frozen y) = frozen y
      ring)
  have herror :
      ‖(∫ y, finite y ∂relativeGaussian d) - (∫ y, frozen y ∂relativeGaussian d)‖ ≤
        (η / 2) * relativeHeatMass Ω hfinite := by
    rw [← integral_sub hfiniteInt hfrozenInt]
    exact hf.2.2.2.trans (mul_le_mul_of_nonneg_right hζK hB)
  refine ⟨ha.1, hfrozenInt, ?_⟩
  calc
    _ = ‖((∫ U, original U ∂frameAverage d) - (∫ y, finite y ∂relativeGaussian d)) +
        ((∫ y, finite y ∂relativeGaussian d) - (∫ y, frozen y ∂relativeGaussian d))‖ := by
      congr 1
      ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ (η / 2) * relativeHeatMass Ω hfinite + (η / 2) * relativeHeatMass Ω hfinite :=
      add_le_add ha.2.2 herror
    _ = _ := by ring

end HighDimensionalNeumannPolya
