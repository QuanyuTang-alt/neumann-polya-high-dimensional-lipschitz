module

public import HighDimensionalNeumannPolya.SourceEndpointHeat

/-!
The Gaussian overlap premise is discharged for actual source layers.
The resulting position-kernel estimate keeps the largest layer and
angular restriction and uses the domain's actual relative heat mass.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_complex_source_layer_position_kernel (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → ∀ f g : Point d → ℂ,
            ComplexPhysicalSourceSupported ε t f → ComplexPhysicalSourceSupported ε t g →
              ContDiff ℝ 1 f → ContDiff ℝ 1 g →
                ComplexSourcePolynomialControl ε t N C f →
                  ComplexSourcePolynomialControl ε t M D g →
                    ∀ s u : Finset (Fin d),
                      ComplexPhysicalBandSupported s f → ComplexPhysicalBandSupported u g →
                        ∀ n m : ℕ, sourceEndpointPositionKernelSq Ω
                          (physicalComplexSourceLayerPiece ε t n f)
                          (physicalComplexSourceLayerPiece ε t m g) r ≤
                            ENNReal.ofReal (C ^ 2 * D ^ 2 * ((n : ℝ) + 3) ^ (2 * N) *
                              ((m : ℝ) + 3) ^ (2 * M) * K *
                                Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
                                  (max s.card u.card : ℕ) / 64) * relativeHeatMass Ω hfinite) := by
  obtain ⟨K, hK, D₀, hD₀, h₀⟩ := uniform_complex_source_layer_overlap ε hT N M
  let a : ℝ := fullWeightExponent ε / 64
  have ha : 0 < a := div_pos (fullWeightExponent_pos ε) (by norm_num)
  refine ⟨K * displacementGaussianHeatConstant a r,
    mul_nonneg hK (displacementGaussianHeatConstant_pos a r).le, D₀, hD₀, ?_⟩
  intro d hd Ω hfinite hpos t ht htT C D hC hD f g hsf hsg hf hg hfc hgc s u hbs hbu n m
  let b := physicalComplexSourceLayerPiece ε t n f
  let c := physicalComplexSourceLayerPiece ε t m g
  let A : ℝ := C ^ 2 * D ^ 2 * ((n : ℝ) + 3) ^ (2 * N) *
    ((m : ℝ) + 3) ^ (2 * M) * K *
      Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 - (max s.card u.card : ℕ) / 64)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hb : Continuous b := (contDiff_physicalComplexSourceLayerPiece t n hf).continuous
  have hc : Continuous c := (contDiff_physicalComplexSourceLayerPiece t m hg).continuous
  have h := h₀ d hd t ht htT C D hC hD f g hsf hsg hf hg hfc hgc s u hbs hbu n m
  have hi : ∀ v : Point d, Integrable (sourceEndpointOverlap b c v) := fun v => (h v).1
  have hm : ∀ v : Point d, (∫ ξ, sourceEndpointOverlap b c v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ A * Real.exp (-a * momentumLength v ^ 2) := by
    intro v
    exact (h v).2.trans_eq (by
      dsimp only [A, a]
      have he : Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 64 -
          fullWeightExponent ε * (max n m : ℕ) / 4 - (max s.card u.card : ℕ) / 64) =
        Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
          (max s.card u.card : ℕ) / 64) *
            Real.exp (-(fullWeightExponent ε / 64) * momentumLength v ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring)
  have hk := sourceEndpointPositionKernelSq_heat_le Ω hfinite hpos (hD₀.trans hd)
    hb hc hi ha hA hm hr
  exact hk.trans_eq (by
    congr 1
    dsimp only [A]
    unfold relativeHeatMass
    ring)

end HighDimensionalNeumannPolya
