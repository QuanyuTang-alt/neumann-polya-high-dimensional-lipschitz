module

public import HighDimensionalNeumannPolya.SourceSingleDensityEndpoint
public import HighDimensionalNeumannPolya.SourceDensitySandwichExponential
public import HighDimensionalNeumannPolya.SourceCutoffRelativeTrace

/-!
Full scalar and ordinary two-endpoint cutoff-error estimates.
Both use the literal cutoff coefficient, whose L¹ and squared L²
masses are controlled by the volume of its actual plateau defect.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem spatialCutoffErrorSymbol_l1_mass_le {Ω : Opens (Point d)}
    {L α : ℝ} {f : Point d → ℝ}
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    (∫ x, ‖(spatialCutoffErrorSymbol hf).symbol x‖) ≤
      L * domainVolume (Ω : Set (Point d)) * α := by
  have h := integrable_and_norm_integral_le_indicator_bound volume hf.measurableSet_defect
    (spatialCutoffDefect_volume_lt_top Ω hfinite f)
    (spatialCutoffErrorSymbol hf).measurable.aestronglyMeasurable (C := 1)
    (fun x => by
      simpa only [spatialCutoffErrorSymbol, Complex.norm_real, Real.norm_eq_abs] using
        (hf.coefficient_bounds hL x).1)
  exact h.2.trans (by simpa only [one_mul] using hf.defect_le)

theorem uniform_source_scalar_cutoff_nuclear (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f : Point d → ℝ,
          ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
              ∀ a b : SupportedComplexSourceFactor ε t d,
                a.factor.degree ≤ N → b.factor.degree ≤ M →
                  a.factor.bound ≤ C → b.factor.bound ≤ D →
                    ∀ s u : Finset (Fin d),
                      ComplexPhysicalBandSupported s a.factor.value →
                        ComplexPhysicalBandSupported u b.factor.value →
                          let A := a.symbol.operator volume * spatialCutoffErrorOperator hf *
                            b.symbol.operator volume
                          IsTraceClass A ∧ traceNorm A ≤ L * C * D * Q *
                            Real.exp (-sourcePositionWordRate ε * (max s.card u.card : ℕ)) *
                              relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_scalar_density_source_exponential ε hT N M
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f hf t ht htT C D hC hD a b ha hb haC hbD s u hs hu
  have hq := (spatialCutoffCoefficientSymbols_integrable hf hL hfinite).1
  have h := h₀ d hd (spatialCutoffErrorSymbol hf) hq t ht htT C D hC hD
    a b ha hb haC hbD s u hs hu
  have hd4 : 4 ≤ d := hd₀.trans hd
  have hW : 0 ≤ weyl d 1 ((d : ℝ) / 2) :=
    (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le
  have hbnd := mul_le_mul_of_nonneg_left (spatialCutoffErrorSymbol_l1_mass_le hf hL hfinite)
    (by positivity : 0 ≤ C * D * Q *
      Real.exp (-sourcePositionWordRate ε * (max s.card u.card : ℕ)) *
        weyl d 1 ((d : ℝ) / 2))
  exact ⟨h.1, (h.2.trans hbnd).trans_eq (by unfold relativeHeatMass; ring)⟩

theorem uniform_source_double_cutoff_endpoint (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f : Point d → ℝ,
          ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
              ∀ a b : SupportedComplexSourceFactor ε t d,
                a.factor.degree ≤ N → b.factor.degree ≤ M →
                  a.factor.bound ≤ C → b.factor.bound ≤ D →
                    ∀ s u : Finset (Fin d),
                      ComplexPhysicalBandSupported s a.factor.value →
                        ComplexPhysicalBandSupported u b.factor.value →
                          let A := a.symbol.operator volume * spatialCutoffErrorOperator hf *
                            b.symbol.operator volume
                          IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                            Real.sqrt L * C * D * Q *
                              Real.exp (-sourcePositionWordRate ε * (max s.card u.card : ℕ)) *
                                Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_source_density_sandwich_exponential ε hT N M
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f hf t ht htT C D hC hD a b ha hb haC hbD s u hs hu
  have hq := (spatialCutoffCoefficientSymbols_integrable hf hL hfinite).1
  have h := h₀ d hd (spatialCutoffErrorSymbol hf) hq (fun _ => Complex.conj_ofReal _)
    t ht htT C D hC hD a b ha hb haC hbD s u hs hu
  have hd4 : 4 ≤ d := hd₀.trans hd
  have hW : 0 ≤ weyl d 1 ((d : ℝ) / 2) :=
    (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le
  have hm : weyl d 1 ((d : ℝ) / 2) *
      (∫ x, ‖(spatialCutoffErrorSymbol hf).symbol x‖ ^ 2) ≤
        L * relativeHeatMass Ω hfinite :=
    (mul_le_mul_of_nonneg_left (spatialCutoffErrorSymbol_sq_mass_le hf hL hfinite) hW).trans_eq
      (by unfold relativeHeatMass; ring)
  have hbnd := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm)
    (by positivity : 0 ≤ C * D * Q *
      Real.exp (-sourcePositionWordRate ε * (max s.card u.card : ℕ)))
  rw [Real.sqrt_mul hL] at hbnd
  exact ⟨h.1, (h.2.trans hbnd).trans_eq (by ring)⟩

end HighDimensionalNeumannPolya
