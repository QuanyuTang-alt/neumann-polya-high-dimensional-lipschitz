module

public import HighDimensionalNeumannPolya.OriginalCutoffWeightedSources
public import HighDimensionalNeumannPolya.SourceScalarResolventIdentity
public import HighDimensionalNeumannPolya.SourceCyclicCancellation

/-!
Full linear trace cancellation with a supported scalar correction.
Inserting the correction into the actual left source endpoint gives
the relative heat scale, without using its global operator norm.
The scalar resolvent identity then supplies the literal H-I.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem SupportedComplexSourceFactor.mul_band_right {ε : ℝ≥0} {t : ℝ}
    (a b : SupportedComplexSourceFactor ε t d) {s : Finset (Fin d)}
    (hb : ComplexPhysicalBandSupported s b.factor.value) :
    ComplexPhysicalBandSupported s (a.mul b).factor.value := by
  intro y hy
  change a.factor.value y * b.factor.value y = 0
  rw [hb y hy, mul_zero]

theorem uniform_source_cutoff_relative_trace (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M P : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f₀ : Point d → ℝ,
          ∀ hf₀ : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f₀,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D E : ℝ, 0 ≤ C → 0 ≤ D → 0 ≤ E →
              ∀ a b v : SupportedComplexSourceFactor ε t d,
                a.factor.degree ≤ N → b.factor.degree ≤ M → v.factor.degree ≤ P →
                  a.factor.bound ≤ C → b.factor.bound ≤ D → v.factor.bound ≤ E →
                    ∀ s u : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                      ComplexPhysicalBandSupported u b.factor.value →
                        let U := spatialDensitySquareSandwich (spatialCutoffErrorSymbol hf₀)
                          ε (t + 1) a.symbol b.symbol
                        let A := positionProjection Ω * v.symbol.operator volume * U
                        IsTraceClass A ∧ ‖operatorTrace A‖ ≤
                          Real.sqrt L * C * D * E * Q *
                            Real.exp (-sourcePositionWordRate ε * (max s.card u.card : ℕ)) *
                              relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_complex_source_cutoff_exponential ε hT (P + N) M
  refine ⟨2 * Q, by positivity, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f₀ hf₀ t ht htT C D E hC hD hE a b v ha hb hv haC hbD hvE
    s u hs hu
  have hbound : (v.mul a).factor.bound ≤ 2 * E * C := by
    change 2 * v.factor.bound * a.factor.bound ≤ 2 * E * C
    exact mul_le_mul (mul_le_mul_of_nonneg_left hvE (by norm_num)) haC
      a.factor.bound_nonneg (by positivity)
  have h := h₀ d hd Ω hfinite hpos L hL f₀ hf₀ t ht htT
    (2 * E * C) D (by positivity) hD (v.mul a) b
    (by change v.factor.degree + a.factor.degree ≤ P + N; omega) hb
    hbound hbD s u (v.mul_band_right a hs) hu
  dsimp only at h ⊢
  have he : positionProjection Ω *
      spatialDensitySquareSandwich (spatialCutoffErrorSymbol hf₀) ε (t + 1)
        (v.mul a).symbol b.symbol =
        positionProjection Ω * v.symbol.operator volume *
          spatialDensitySquareSandwich (spatialCutoffErrorSymbol hf₀) ε (t + 1)
            a.symbol b.symbol := by
    simp only [spatialDensitySquareSandwich, v.mul_operator a, mul_assoc]
  rw [he] at h
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.trans_eq (by ring)⟩

theorem uniform_source_cutoff_resolvent_linear_trace (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M P : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f₀ : Point d → ℝ,
          ∀ hf₀ : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f₀,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D E : ℝ, 0 ≤ C → 0 ≤ D → 0 ≤ E →
              ∀ a b v : SupportedComplexSourceFactor ε t d,
                a.factor.degree ≤ N → b.factor.degree ≤ M → v.factor.degree ≤ P →
                  a.factor.bound ≤ C → b.factor.bound ≤ D → v.factor.bound ≤ E →
                    ∀ s u : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                      ComplexPhysicalBandSupported u b.factor.value →
                        ∀ ν : BoundedSymbol (Point d), ∀ Λ : ℝ,
                          (∀ ξ, 1 + v.symbol.symbol ξ = (1 - (Λ : ℂ)⁻¹ * ν.symbol ξ)⁻¹) →
                          (∀ ξ, 1 - (Λ : ℂ)⁻¹ * ν.symbol ξ ≠ 0) →
                            let U := spatialDensitySquareSandwich (spatialCutoffErrorSymbol hf₀)
                              ε (t + 1) a.symbol b.symbol
                            let H := relativeResolvent ((Λ⁻¹ : ℂ) • ν.operator volume)
                            let A := positionProjection Ω * (H - 1) * U
                            IsTraceClass A ∧ ‖operatorTrace A‖ ≤
                              Real.sqrt L * C * D * E * Q *
                                Real.exp (-sourcePositionWordRate ε * (max s.card u.card : ℕ)) *
                                  relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_source_cutoff_relative_trace ε hT N M P
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f₀ hf₀ t ht htT C D E hC hD hE a b v ha hb hv haC hbD hvE
    s u hs hu ν Λ hvν hn
  have h := h₀ d hd Ω hfinite hpos L hL f₀ hf₀ t ht htT C D E hC hD hE a b v
    ha hb hv haC hbD hvE s u hs hu
  have he := (boundedSymbol_relativeResolvent_eq volume Λ ν v.symbol hvν hn).2
  dsimp only
  rw [he, add_sub_cancel_left]
  exact h

end HighDimensionalNeumannPolya
