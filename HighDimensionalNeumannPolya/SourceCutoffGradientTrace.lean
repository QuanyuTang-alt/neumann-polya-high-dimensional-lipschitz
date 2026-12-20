module

public import HighDimensionalNeumannPolya.SourceVectorDensityTrace
public import HighDimensionalNeumannPolya.SourceCutoffLinearTraceHeat

/-!
The complete actual gradient correction between source layers has
a uniform nuclear bound by the relative heat mass. Both q₀ and the
entire vector q₁ are supported in the cutoff defect. All coefficient
and directional estimates are proved from the cutoff conditions.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem spatialCutoffGradient_coefficient_masses_le
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    (∫ x : Point d, ‖(spatialCutoffQ0Symbol hf hL).symbol x‖) ≤
      L ^ 3 * domainVolume (Ω : Set (Point d)) * α ∧
    (∫ x : Point d, ‖(spatialCutoffVectorDensity hf hL).value x‖) ≤
      L ^ 2 * domainVolume (Ω : Set (Point d)) * α := by
  have hfin := spatialCutoffDefect_volume_lt_top Ω hfinite f
  have h₀ := integrable_and_norm_integral_le_indicator_bound volume hf.measurableSet_defect
    hfin (spatialCutoffQ0Symbol hf hL).measurable.aestronglyMeasurable
    (fun x => by
      change ‖(spatialCutoffQ0 Ω f x : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf.coefficient_bounds hL x).2.1]
      exact (hf.coefficient_bounds hL x).2.2.1)
  have h₁ := integrable_and_norm_integral_le_indicator_bound volume hf.measurableSet_defect
    hfin (spatialCutoffVectorDensity hf hL).measurable.aestronglyMeasurable
    (fun x => (hf.coefficient_bounds hL x).2.2.2.1)
  refine ⟨h₀.2.trans ((mul_le_mul_of_nonneg_left hf.defect_le (sq_nonneg L)).trans_eq
    (by ring)), h₁.2.trans ((mul_le_mul_of_nonneg_left hf.defect_le hL).trans_eq (by ring))⟩

theorem uniform_spatial_cutoff_gradient_source_layer_traceNorm (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f₀ : Point d → ℝ,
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
                                let r := complexSourceBoundedSymbol
                                  (contDiff_physicalComplexSourceLayerPiece t m hg) (hsg.layerPiece m)
                                let A := l.operator volume *
                                  spatialCutoffGradientOperator hf₀ hL
                                    (supportedMomentumShellTime (d := d) ε (t + 1)) * r.operator volume
                                IsTraceClass A ∧ traceNorm A ≤
                                  (L ^ 3 + L ^ 2) * C * D * K *
                                    Real.exp (-fullWeightExponent ε * ((n : ℝ) + m) / 2 -
                                      ((s.card : ℝ) + u.card) / 64) * relativeHeatMass Ω hfinite := by
  obtain ⟨K₁, hK₁, D₁, hD₁4, h₁⟩ := uniform_scalar_density_source_layer_traceNorm ε hT N M
  obtain ⟨K₂, hK₂, D₂, _, h₂⟩ := uniform_vector_density_source_layer_traceNorm ε hT N M
  let K₀ := K₁ + K₂
  have hK₀ : 0 ≤ K₀ := add_nonneg hK₁ hK₂
  refine ⟨K₀, hK₀, max D₁ D₂, hD₁4.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite L hL f₀ hf₀ t ht htT C D hC hD f g hsf hsg hf hg hfc hgc
    s u hs hu n m
  let l := complexSourceBoundedSymbol (contDiff_physicalComplexSourceLayerPiece t n hf)
    (hsf.layerPiece n)
  let r := complexSourceBoundedSymbol (contDiff_physicalComplexSourceLayerPiece t m hg)
    (hsg.layerPiece m)
  let S := l.operator volume * spatialCutoffQ0Operator hf₀ hL * r.operator volume
  let A := vectorDensityGradientCommutator (spatialCutoffVectorDensity hf₀ hL) ε (t + 1) l r
  let p := -fullWeightExponent ε * ((n : ℝ) + m) / 2 - ((s.card : ℝ) + u.card) / 64
  have hsc := h₁ d ((le_max_left D₁ D₂).trans hd) (spatialCutoffQ0Symbol hf₀ hL)
    (spatialCutoffCoefficientSymbols_integrable hf₀ hL hfinite).2.1 t ht htT C D hC hD
    f g hsf hsg hf hg hfc hgc s u hs hu n m
  have hvc := h₂ d ((le_max_right D₁ D₂).trans hd) (spatialCutoffVectorDensity hf₀ hL)
    (spatialCutoffVectorDensity_integrable hf₀ hL hfinite) t ht htT C D hC hD
    f g hsf hsg hf hg hfc hgc s u hs hu n m
  have hmass := spatialCutoffGradient_coefficient_masses_le hf₀ hL hfinite
  have hα := normalizedHeatLoss_nonneg Ω hfinite (1 / 4)
  have hV : 0 ≤ domainVolume (Ω : Set (Point d)) := ENNReal.toReal_nonneg
  have hd4 : 4 ≤ d := hD₁4.trans ((le_max_left D₁ D₂).trans hd)
  have hW : 0 ≤ weyl d 1 ((d : ℝ) / 2) :=
    (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le
  have hsb : traceNorm S ≤ L ^ 3 * C * D * K₀ * Real.exp p * relativeHeatMass Ω hfinite := by
    apply hsc.2.trans
    calc
      _ ≤ C * D * K₀ * Real.exp p * weyl d 1 ((d : ℝ) / 2) *
          (L ^ 3 * domainVolume (Ω : Set (Point d)) * normalizedHeatLoss Ω hfinite (1 / 4)) := by
        dsimp only [K₀, p]
        gcongr
        · exact le_add_of_nonneg_right hK₂
        · exact hmass.1
      _ = _ := by unfold relativeHeatMass; ring
  have hvb : traceNorm A ≤ L ^ 2 * C * D * K₀ * Real.exp p * relativeHeatMass Ω hfinite := by
    apply hvc.2.trans
    calc
      _ ≤ C * D * K₀ * Real.exp p * weyl d 1 ((d : ℝ) / 2) *
          (L ^ 2 * domainVolume (Ω : Set (Point d)) * normalizedHeatLoss Ω hfinite (1 / 4)) := by
        dsimp only [K₀, p]
        gcongr
        · exact le_add_of_nonneg_left hK₁
        · exact hmass.2
      _ = _ := by unfold relativeHeatMass; ring
  have he : l.operator volume * spatialCutoffGradientOperator hf₀ hL
      (supportedMomentumShellTime (d := d) ε (t + 1)) * r.operator volume = -S + Complex.I • A := by
    simp only [S, A, spatialCutoffGradientOperator, spatialCutoffQ0Operator,
      vectorDensityGradientCommutator, spatialCutoffVectorDensity_component,
      spatialCutoffQ1Operator, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  dsimp only
  rw [he]
  refine ⟨hsc.1.neg.add (hvc.1.smul Complex.I), (traceNorm_add_le hsc.1.neg
    (hvc.1.smul Complex.I)).trans ?_⟩
  rw [traceNorm_neg hsc.1, traceNorm_smul hvc.1 Complex.I, Complex.norm_I, one_mul]
  exact (add_le_add hsb hvb).trans_eq (by dsimp only [p]; ring)

end HighDimensionalNeumannPolya
