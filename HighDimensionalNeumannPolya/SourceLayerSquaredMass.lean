module

public import HighDimensionalNeumannPolya.SourceEndpointOverlap

/-!
Uniform squared masses of the actual complex X+g layers. Both their
integrability and their simultaneous layer and angular decay are proved
before using the masses in a two-endpoint kernel.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_complex_source_layer_squared_mass (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C : ℝ, 0 ≤ C →
        ∀ f : Point d → ℂ, ComplexPhysicalSourceSupported ε t f → ContDiff ℝ 1 f →
          ComplexSourcePolynomialControl ε t N C f → ∀ s : Finset (Fin d),
            ComplexPhysicalBandSupported s f → ∀ n : ℕ,
              Integrable (fun ξ : Point d =>
                ‖physicalComplexSourceLayerPiece ε t n f (physicalMomentum ξ)‖ ^ 2) ∧
              ((∫ ξ : Point d,
                ‖physicalComplexSourceLayerPiece ε t n f (physicalMomentum ξ)‖ ^ 2) /
                  weyl d 1 ((d : ℝ) / 2) ≤ C ^ 2 * K *
                    Real.exp (-fullWeightExponent ε * (n : ℝ) - (s.card : ℝ) / 32)) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_complex_source_angular_lower_squares ε hT (N + 1)
  obtain ⟨D', hD'⟩ := exists_nat_ge (4 * (T + 1 + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨4 * sourceLayerConstant ε ^ 2 * K * Real.exp (fullWeightExponent ε),
    by positivity, max D (max D' 4), (le_max_right D' 4).trans (le_max_right D _), ?_⟩
  intro d hd t ht htT C hC f hs hf hc s hb n
  have hd4 : 4 ≤ d := ((le_max_right D' 4).trans (le_max_right D _)).trans hd
  have hDd : (D' : ℝ) ≤ d := by
    exact_mod_cast ((le_max_left D' 4).trans (le_max_right D _)).trans hd
  have hp : 2 * (|t + 1| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by linarith only [ht] : 0 ≤ t + 1)]
    linarith only [hD', hDd, htT]
  let e : Point d := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one _
  have hlc := hc.layerPiece hf hC n
  have hlf := contDiff_physicalComplexSourceLayerPiece (ε := ε) t n hf
  have hls := hs.layerPiece n
  refine ⟨(hls.integrable_source_squares hlf hlc ht hp e he).1, ?_⟩
  have h := (hD d ((le_max_left D _).trans hd) t ht htT
    (2 * C * sourceLayerConstant ε) ((n : ℝ) - 1) _
    hls hlf hlc s (hb.layerPiece n) (hs.layerPiece_lowerSupported n) e he).1
  convert h using 1
  rw [show -fullWeightExponent ε * ((n : ℝ) - 1) - (s.card : ℝ) / 32 =
    fullWeightExponent ε + (-fullWeightExponent ε * (n : ℝ) - (s.card : ℝ) / 32) by ring,
    Real.exp_add]
  ring

end HighDimensionalNeumannPolya
