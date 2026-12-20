module

public import HighDimensionalNeumannPolya.SpatialDensityEndpointBounds
public import HighDimensionalNeumannPolya.SourcePositionOperators

/-!
The actual squared-displacement sandwich of an arbitrary real
integrable bounded density has uniform layer and angular bounds.
The coefficient is allowed to change sign and have unbounded support.
The spatial cutoff error gives the manuscript's V*alpha scale.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem spatialCutoffErrorSymbol_sq_mass_le {Ω : Opens (Point d)}
    {L α : ℝ} {f : Point d → ℝ}
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    (∫ x, ‖(spatialCutoffErrorSymbol hf).symbol x‖ ^ 2) ≤
      L * domainVolume (Ω : Set (Point d)) * α := by
  have h := integrable_and_norm_integral_le_indicator_bound volume
    hf.measurableSet_defect (spatialCutoffDefect_volume_lt_top Ω hfinite f)
    (g := fun x => spatialCutoffError Ω f x ^ 2) (C := 1)
    (hf.measurable_coefficients.1.pow_const 2).aestronglyMeasurable
    (fun x => by
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (spatialCutoffError Ω f x))] using
        (hf.coefficient_bounds hL x).2.2.2.2)
  have he : (∫ x, ‖(spatialCutoffErrorSymbol hf).symbol x‖ ^ 2) =
      ∫ x, ‖spatialCutoffError Ω f x ^ 2‖ := by
    simp only [spatialCutoffErrorSymbol, Complex.norm_real, Real.norm_eq_abs,
      abs_pow, sq_abs]
  rw [he]
  exact h.2.trans (by simpa only [one_mul] using hf.defect_le)

theorem uniform_complex_source_layer_density_square (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ q : BoundedSymbol (Point d), Integrable q.symbol →
        (∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x) →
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
                              let A := spatialDensitySquareSandwich q ε (t + 1) l v
                              IsTraceClass A ∧ operatorTrace A = 0 ∧ IsHilbertSchmidt A ∧
                                hilbertSchmidtSq A ≤ ENNReal.ofReal
                                  (C ^ 2 * D ^ 2 * ((n : ℝ) + 3) ^ (2 * N) *
                                    ((m : ℝ) + 3) ^ (2 * M) * K *
                                      Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
                                        (max s.card u.card : ℕ) / 64) *
                                          weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2) := by
  obtain ⟨K, hK, d₀, hd₀, h₀⟩ := uniform_complex_source_layer_overlap ε hT N M
  let a := fullWeightExponent ε / 64
  have ha : 0 < a := div_pos (fullWeightExponent_pos ε) (by norm_num)
  refine ⟨K * displacementGaussianConstant a 2,
    mul_nonneg hK (displacementGaussianConstant_pos a 2).le, d₀, hd₀, ?_⟩
  intro d hd q hq hreal t ht htT C D hC hD f g hsf hsg hf hg hc hd' s u hs hu n m
  let b := physicalComplexSourceLayerPiece ε t n f
  let c := physicalComplexSourceLayerPiece ε t m g
  let l := complexSourceBoundedSymbol (contDiff_physicalComplexSourceLayerPiece t n hf)
    (hsf.layerPiece n)
  let v := complexSourceBoundedSymbol (contDiff_physicalComplexSourceLayerPiece t m hg)
    (hsg.layerPiece m)
  let S := C ^ 2 * D ^ 2 * ((n : ℝ) + 3) ^ (2 * N) * ((m : ℝ) + 3) ^ (2 * M) * K *
    Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
      (max s.card u.card : ℕ) / 64)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have h := h₀ d hd t ht htT C D hC hD f g hsf hsg hf hg hc hd' s u hs hu n m
  have hi : ∀ w : Point d, Integrable (sourceEndpointOverlap b c w) := fun w => (h w).1
  have hm : ∀ w : Point d, (∫ ξ, sourceEndpointOverlap b c w ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ S * Real.exp (-a * momentumLength w ^ 2) := by
    intro w
    exact (h w).2.trans_eq (by
      dsimp only [S, a]
      have he : Real.exp (-fullWeightExponent ε * momentumLength w ^ 2 / 64 -
          fullWeightExponent ε * (max n m : ℕ) / 4 -
            (max s.card u.card : ℕ) / 64) =
          Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
            (max s.card u.card : ℕ) / 64) *
              Real.exp (-(fullWeightExponent ε / 64) * momentumLength w ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring)
  have hl := complexSourceBoundedSymbol_frozenSupported
    (contDiff_physicalComplexSourceLayerPiece t n hf) (hsf.layerPiece n)
  have hv := complexSourceBoundedSymbol_frozenSupported
    (contDiff_physicalComplexSourceLayerPiece t m hg) (hsg.layerPiece m)
  have htrace := spatialDensitySquareSandwich_trace_zero q hq ε (t + 1) l v
    (frozenSupported_memLp ε (t + 1) l hl) (frozenSupported_memLp ε (t + 1) v hv)
  have hsq := spatialDensitySquareSandwich_hilbertSchmidtSq_le q hq hreal (hd₀.trans hd)
    ε (t + 1) l v hl hv
    (contDiff_physicalComplexSourceLayerPiece t n hf).continuous
    (contDiff_physicalComplexSourceLayerPiece t m hg).continuous
    (fun _ => rfl) (fun _ => rfl) hi ha hS hm
  dsimp only
  refine ⟨htrace.1, htrace.2, hsq.1, hsq.2.trans_eq ?_⟩
  congr 1
  dsimp only [S]
  ring

theorem uniform_complex_source_layer_cutoff_error_square (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ _hfinite : volume (Ω : Set (Point d)) < ∞,
        ∀ L α : ℝ, 0 ≤ L → ∀ f₀ : Point d → ℝ,
          ∀ hf₀ : SpatialCutoffAdmissible Ω L α f₀,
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
                                IsTraceClass A ∧ operatorTrace A = 0 ∧ IsHilbertSchmidt A ∧
                                  hilbertSchmidtSq A ≤ ENNReal.ofReal
                                    (C ^ 2 * D ^ 2 * ((n : ℝ) + 3) ^ (2 * N) *
                                      ((m : ℝ) + 3) ^ (2 * M) * K *
                                        Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
                                          (max s.card u.card : ℕ) / 64) *
                                            weyl d 1 ((d : ℝ) / 2) *
                                              (L * domainVolume (Ω : Set (Point d)) * α)) := by
  obtain ⟨K, hK, d₀, hd₀, h₀⟩ := uniform_complex_source_layer_density_square ε hT N M
  refine ⟨K, hK, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite L α hL f₀ hf₀ t ht htT C D hC hD f g hsf hsg hf hg hc hd' s u hs hu n m
  have hq := (spatialCutoffCoefficientSymbols_integrable hf₀ hL hfinite).1
  have h := h₀ d hd _ hq (fun _ => Complex.conj_ofReal _) t ht htT
    C D hC hD f g hsf hsg hf hg hc hd' s u hs hu n m
  dsimp only at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left
    (spatialCutoffErrorSymbol_sq_mass_le hf₀ hL hfinite) (by
      have hd4 : 4 ≤ d := hd₀.trans hd
      have hW : 0 ≤ weyl d 1 ((d : ℝ) / 2) :=
        (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le
      positivity)

end HighDimensionalNeumannPolya
