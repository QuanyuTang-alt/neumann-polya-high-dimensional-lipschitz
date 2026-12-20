module

public import HighDimensionalNeumannPolya.SeparatedFullAngularMixing

/-!
The actual original retained word has a Haar mean arbitrarily close,
on the relative heat scale, to an actual finite Gaussian radial sum.
This is the finite approximation stage; identification and removal of
the Gaussian approximation remain separate analytic steps.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem retainedFullWord_angular_finiteGaussian_approximation_with_C1 {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    ∃ ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X],
      (∀ s, retainedCoefficientC1Error a δ s.radiusParameter s.powers
        s.radial s.angular s.parameter (ps s).1 (ps s).2 ζ) ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      let original (U : OrthogonalFrame d) :=
        scalarSourceRelativeTrace Ω τ hτ xs
          (fun s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind
      Integrable original (frameAverage d) ∧
        ‖(∫ U, original U ∂frameAverage d) -
          separatedFullSourceGaussianTrace Ω ε t r τ hτ
            (xs.map (fun s => s.separatedGroup (ps s)))‖ ≤
          η * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, D, happrox⟩ := retainedFullSource_haar_relativeTrace_approximation_with_C1
    ha hδ ε xs hn τ hτ
  have hK1 : 0 < K + 1 := by linarith only [hK]
  let ξ : ℝ≥0 := ⟨min ζ (η / (2 * (K + 1))),
    (lt_min hζ (div_pos hη (mul_pos (by norm_num) hK1))).le⟩
  have hξ : 0 < ξ := lt_min hζ (div_pos hη (mul_pos (by norm_num) hK1))
  have hξζ : (ξ : ℝ) ≤ ζ := min_le_left _ _
  have hξK : (ξ : ℝ) * K ≤ η / 2 := by
    calc
      _ ≤ (η / (2 * (K + 1))) * K :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hK
      _ ≤ (η / (2 * (K + 1))) * (K + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = η / 2 := by
        field_simp
  obtain ⟨ps, hC1, hps⟩ := happrox ξ hξ
  let gs := xs.map (fun s => s.separatedGroup (ps s))
  have hgs : 2 ≤ gs.length := by rw [List.length_map]; exact hn
  obtain ⟨DA, hDA⟩ := uniform_separatedFullSourceAngularMixing ε gs hgs τ hτ (half_pos hη)
  refine ⟨ps, fun s => (hC1 s).mono hξζ, max 4 (max D DA), ?_⟩
  intro d hd Ω hfinite hpos t r hr
  let original (U : OrthogonalFrame d) :=
    scalarSourceRelativeTrace Ω τ hτ xs
      (fun s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind
  let finite (U : OrthogonalFrame d) := retainedFullSourceRelativeTrace Ω ε t r τ hτ xs ps U
  have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
  have hdD : D ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hdA : DA ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have hp := hps d hdD Ω hfinite hpos t r hr
  have hm := hDA d hdA Ω hfinite hpos t r hr
  have he (U : OrthogonalFrame d) : finite U =
      scalarSourceRelativeTrace Ω τ hτ gs
        (fun g => separatedFrameSumSymbol g.profiles ε t r U) SeparatedSourceGroup.kind :=
    (separatedFullSourceChoices_relativeTrace Ω hfinite ε t r τ hτ gs hgs U).symm
  have hfiniteInt : Integrable finite (frameAverage d) :=
    hm.1.congr (Filter.Eventually.of_forall fun U => (he U).symm)
  have herrorInt : Integrable (fun U => finite U - original U) (frameAverage d) := hp.2.1
  have horiginalInt : Integrable original (frameAverage d) :=
    (hfiniteInt.sub herrorInt).congr (Filter.Eventually.of_forall fun U => by
      change finite U - (finite U - original U) = original U
      ring)
  have herror :
      ‖(∫ U, finite U ∂frameAverage d) - (∫ U, original U ∂frameAverage d)‖ ≤
        (η / 2) * relativeHeatMass Ω hfinite := by
    rw [← integral_sub hfiniteInt horiginalInt]
    exact hp.2.2.2.trans (mul_le_mul_of_nonneg_right hξK hB)
  have hmix :
      ‖(∫ U, finite U ∂frameAverage d) -
        separatedFullSourceGaussianTrace Ω ε t r τ hτ gs‖ ≤
        (η / 2) * relativeHeatMass Ω hfinite := by
    simp_rw [he]
    exact hm.2
  refine ⟨horiginalInt, ?_⟩
  calc
    _ = ‖((∫ U, original U ∂frameAverage d) - (∫ U, finite U ∂frameAverage d)) +
        ((∫ U, finite U ∂frameAverage d) -
          separatedFullSourceGaussianTrace Ω ε t r τ hτ gs)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ (η / 2) * relativeHeatMass Ω hfinite + (η / 2) * relativeHeatMass Ω hfinite :=
      add_le_add (by rw [norm_sub_rev]; exact herror) hmix
    _ = _ := by ring

theorem retainedFullWord_angular_finiteGaussian_approximation {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X], ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      let original (U : OrthogonalFrame d) :=
        scalarSourceRelativeTrace Ω τ hτ xs
          (fun s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind
      Integrable original (frameAverage d) ∧
        ‖(∫ U, original U ∂frameAverage d) -
          separatedFullSourceGaussianTrace Ω ε t r τ hτ
            (xs.map (fun s => s.separatedGroup (ps s)))‖ ≤
          η * relativeHeatMass Ω hfinite := by
  obtain ⟨ps, _, D, hb⟩ :=
    retainedFullWord_angular_finiteGaussian_approximation_with_C1 ha hδ ε xs hn τ hτ hη hη
  exact ⟨ps, D, hb⟩

end HighDimensionalNeumannPolya
