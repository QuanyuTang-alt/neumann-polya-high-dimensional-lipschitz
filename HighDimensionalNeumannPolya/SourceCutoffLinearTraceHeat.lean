module

public import HighDimensionalNeumannPolya.SourceDensityPairingBounds

/-!
Uniform single-position traces for the actual cutoff-error displacement
sandwich. The cutoff uses the actual normalized heat loss. The layer
and angular constants precede every dimension, domain and cutoff.
There is no assumed trace or Hilbert--Schmidt comparison estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem sqrt_pair_le_of_mass_le {A H G B Q L : ℝ}
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hQ₀ : 0 ≤ Q) (hL : 0 ≤ L) (hQ : Q ≤ L * B) :
    Real.sqrt (A * H * B) * Real.sqrt (A * G * Q) ≤
      A * Real.sqrt (H * G) * Real.sqrt L * B := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ A * H * B),
    Real.sq_sqrt (by positivity : 0 ≤ A * G * Q)]
  simp only [mul_pow, Real.sq_sqrt (mul_nonneg hH hG), Real.sq_sqrt hL]
  have h := mul_le_mul_of_nonneg_left hQ
    (show 0 ≤ A ^ 2 * H * G * B by positivity)
  nlinarith only [h]

theorem uniform_complex_source_layer_cutoff_linear_trace (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f₀ : Point d → ℝ,
          ∀ hf₀ : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f₀,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
              ∀ f g : Point d → ℂ,
                ∀ hsf : ComplexPhysicalSourceSupported ε t f,
                  ∀ hsg : ComplexPhysicalSourceSupported ε t g,
                    ∀ hf : ContDiff ℝ 1 f, ∀ hg : ContDiff ℝ 1 g,
                      ComplexSourcePolynomialControl ε t N C f →
                        ComplexSourcePolynomialControl ε t M D g →
                          ∀ s u : Finset (Fin d),
                            ComplexPhysicalBandSupported s f → ComplexPhysicalBandSupported u g →
                              ∀ n m : ℕ,
                                let l := complexSourceBoundedSymbol
                                  (contDiff_physicalComplexSourceLayerPiece t n hf) (hsf.layerPiece n)
                                let v := complexSourceBoundedSymbol
                                  (contDiff_physicalComplexSourceLayerPiece t m hg) (hsg.layerPiece m)
                                let A := spatialDensitySquareSandwich
                                  (spatialCutoffErrorSymbol hf₀) ε (t + 1) l v
                                IsTraceClass A ∧ operatorTrace A = 0 ∧
                                  IsTraceClass (positionProjection Ω * A) ∧
                                    ‖operatorTrace (positionProjection Ω * A)‖ ≤
                                      Real.sqrt L * C * D * ((n : ℝ) + 3) ^ N *
                                        ((m : ℝ) + 3) ^ M * K *
                                          Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 -
                                            (max s.card u.card : ℕ) / 128) *
                                              relativeHeatMass Ω hfinite := by
  obtain ⟨K₀, hK₀, d₀, hd₀, h₀⟩ := uniform_complex_source_layer_density_square ε hT N M
  obtain ⟨K₁, hK₁, d₁, hd₁, h₁⟩ := uniform_complex_source_layer_absolute_overlap ε hT N M
  let a := fullWeightExponent ε / 128
  have ha : 0 < a := div_pos (fullWeightExponent_pos ε) (by norm_num)
  let H := displacementGaussianHeatConstant a 2
  let G := displacementGaussianConstant a 0
  have hH : 0 ≤ H := (displacementGaussianHeatConstant_pos a 2).le
  have hG : 0 ≤ G := (displacementGaussianConstant_pos a 0).le
  refine ⟨K₁ * Real.sqrt (H * G), mul_nonneg hK₁ (Real.sqrt_nonneg _),
    max d₀ d₁, hd₀.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos L hL f₀ hf₀ t ht htT C D hC hD f g hsf hsg hf hg hc hd' s u hs hu n m
  have hd4 : 4 ≤ d := hd₀.trans ((le_max_left _ _).trans hd)
  let b := physicalComplexSourceLayerPiece ε t n f
  let c := physicalComplexSourceLayerPiece ε t m g
  let A := C * D * ((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M * K₁ *
    Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 -
      (max s.card u.card : ℕ) / 128)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have h := h₁ d ((le_max_right _ _).trans hd) t ht htT C D hC hD
    f g hsf hsg hf hg hc hd' s u hs hu n m
  have hi : ∀ w : Point d, Integrable (sourceAbsoluteOverlap b c w) := fun w => (h w).1
  have hm : ∀ w : Point d, (∫ ξ, sourceAbsoluteOverlap b c w ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ A * Real.exp (-a * momentumLength w ^ 2) := by
    intro w
    exact (h w).2.trans_eq (by
      dsimp only [A, a]
      have he : Real.exp (-fullWeightExponent ε * momentumLength w ^ 2 / 128 -
          fullWeightExponent ε * (max n m : ℕ) / 8 -
            (max s.card u.card : ℕ) / 128) =
          Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 -
            (max s.card u.card : ℕ) / 128) *
              Real.exp (-(fullWeightExponent ε / 128) * momentumLength w ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring)
  have hq := (spatialCutoffCoefficientSymbols_integrable hf₀ hL hfinite).1
  have hsq := h₀ d ((le_max_left _ _).trans hd) _ hq (fun _ => Complex.conj_ofReal _)
    t ht htT C D hC hD f g hsf hsg hf hg hc hd' s u hs hu n m
  have htrace := sourceDensitySquare_projection_trace Ω hfinite _ hq
    (fun _ => Complex.conj_ofReal _)
    (contDiff_physicalComplexSourceLayerPiece t n hf)
    (contDiff_physicalComplexSourceLayerPiece t m hg) (hsf.layerPiece n) (hsg.layerPiece m)
    hsq.2.2.1
  have hpair := sourceDensityPositionPairing_integrable_and_bound Ω hfinite hpos hd4
    _ hq (fun _ => Complex.conj_ofReal _)
    (contDiff_physicalComplexSourceLayerPiece t n hf).continuous
    (contDiff_physicalComplexSourceLayerPiece t m hg).continuous hi ha hA hm
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have hW : 0 ≤ weyl d 1 ((d : ℝ) / 2) :=
    (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le
  have hQ₀ : 0 ≤ weyl d 1 ((d : ℝ) / 2) *
      (∫ x, ‖(spatialCutoffErrorSymbol hf₀).symbol x‖ ^ 2) :=
    mul_nonneg hW (integral_nonneg fun x => sq_nonneg _)
  have hQ : weyl d 1 ((d : ℝ) / 2) *
      (∫ x, ‖(spatialCutoffErrorSymbol hf₀).symbol x‖ ^ 2) ≤
        L * relativeHeatMass Ω hfinite :=
    (mul_le_mul_of_nonneg_left (spatialCutoffErrorSymbol_sq_mass_le hf₀ hL hfinite) hW).trans_eq
      (by unfold relativeHeatMass; ring)
  dsimp only at htrace hsq ⊢
  refine ⟨hsq.1, hsq.2.1, htrace.1, ?_⟩
  rw [htrace.2.2]
  change ‖∫ z : Point d × Point d, sourceDensityPositionPairing Ω _ b c z.1 z.2
    ∂volume.prod volume‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans (hpair.2.trans ?_)
  have hroot := sqrt_pair_le_of_mass_le hA hH hG hB hQ₀ hL hQ
  refine (le_trans (le_of_eq ?_) hroot).trans_eq ?_
  · congr 2
    ring
  · dsimp only [A]
    ring

end HighDimensionalNeumannPolya
