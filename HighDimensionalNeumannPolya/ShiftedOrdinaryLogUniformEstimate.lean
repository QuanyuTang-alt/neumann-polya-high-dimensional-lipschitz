module

public import HighDimensionalNeumannPolya.ShiftedOrdinaryResolventTrace
public import HighDimensionalNeumannPolya.ScalarSpectralLogDerivative

/-!
The original shifted ordinary quantum-minus-classical logarithm and its
actual Lambda derivative satisfy a uniform estimate on the entire strip.
There is no assumed source identity or logarithmic error premise.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1200000

theorem uniform_ordinaryShiftedSignedLogAnalyticDifference_estimate (ε : ℝ≥0)
    {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l s u σ Λ M : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
              0 ≤ l → l ≤ 2 → 0 < u → Λ₀ ≤ Λ → 0 ≤ M →
                ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                  ∀ j : Fin d, |σ| = 1 → |s| ≤ ε * decayWeight j.val →
                    u ≤ ε * decayWeight j.val →
                      ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                        ∀ hv : ∀ y, |b y| ≤ 1, (∀ y, ‖fderiv ℝ b y‖ ≤ M) →
                          (∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) →
                            (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                              ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                PhysicalBandSupported w b →
                                  ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                    ∀ τ : ℝ≥0, 0 < τ →
                                      let f := fun L : ℝ =>
                                        ordinarySignedLogAnalyticDifference Ω hfinite ε ha
                                          (hδ.trans_le hδt) l r j σ b hb hv L
                                            ((s : ℂ) + Complex.I * u)
                                      ‖f Λ‖ + Λ * ‖deriv f Λ‖ ≤
                                        Λ⁻¹ * C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
                                          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                            relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryShiftedSigned_resolvent_trace_estimate ε ha hδ hT hΛ₀ hε hεδ
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l s u σ Λ M hδt htT hl hl₂ hu hΛ hM r hr j hσ hs huε
    b hb hv hd hang hsource v w hbv hbw n hnv hnw τ hτ
  have hd₂ : 2 ≤ d := by omega
  let J := ordinaryShiftedInverseRootSourceFactor hd₂ ε hδ hδt htT hl hl₂ hε hεδ
    r hr j hσ hs hu huε
  let ν := controlledSignedNu ε ha t b hM hb hv hd J
  let A := ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
    l r j σ (angularBoundedSymbol b hb hv) ((s : ℂ) + Complex.I * u)
  have hA := controlledOrdinaryShiftedSignedNumerator_eq_analytic hd₂ Ω hfinite hτ ε ha hδ
    hδt htT hl hl₂ hε hεδ hM r hr j hσ hs hu huε b hb hv hd hsource
  have hunit : ∀ L : ℝ, 0 < L → IsUnit (1 - (L⁻¹ : ℂ) • A.operator) := by
    intro L hL
    exact (ordinarySignedAnalyticFamily_shifted_resolvent Ω hfinite ε ha hδ hδt hl hl₂ hL
      hε hεδ r hr j hσ hs hu huε (angularBoundedSymbol b hb hv)
      (angularBoundedSymbol_frozen_source ε t b hb hv hsource)
      (angularBoundedSymbol_real b hb hv)
      (angularBoundedSymbol_ordinary_support b hb hv j σ hang)).1
  obtain ⟨hc, K, hK, hsupp⟩ := supportedComplexSourceFactor_symbol_compact ν
  have hno : ∀ ξ, NoPositiveRealValue (ν.symbol.symbol ξ) := by
    intro ξ
    exact physicalOrdinaryShiftedSignedNu_noPositiveRealValue ε hδ hδt hl hε hεδ r hr
      j hσ hs hu huε a b hang (physicalMomentum ξ)
  have herror : ∀ L : ℝ, Λ₀ ≤ L →
      ‖scalarRelativeResolventTraceError A ν.symbol.symbol
        (domainVolume (Ω : Set (Point d))) L‖ ≤
        L⁻¹ * (C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite) := by
    intro L hL
    have he := h₀ d hdim Ω hfinite hpos t l s u σ L M hδt htT hl hl₂ hu hL hM
      r hr j hσ hs huε b hb hv hd hang hsource v w hbv hbw n hnv hnw τ hτ
    have hh := he.relative_error_bound A ν.symbol.symbol hA (fun _ => rfl)
    exact hh.trans_eq (by ring)
  have he := (spectralTraceLogDifference_analytic_norm_le A hc hK hsupp hno
    (domainVolume (Ω : Set (Point d))) hΛ₀ hΛ hunit herror).trans_eq (by
      show Λ⁻¹ * (2 * (C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
        Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite)) =
          Λ⁻¹ * (2 * C) * (1 + M) ^ 20 * u⁻¹ ^ 21 *
            Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
      ring)
  have heq : (fun L : ℝ => ordinarySignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ b hb hv L ((s : ℂ) + Complex.I * u)) =
      spectralTraceLogDifference A ν.symbol.symbol (domainVolume (Ω : Set (Point d))) := by
    funext L
    exact ordinarySignedLogAnalyticDifference_shifted_eq Ω hfinite ε ha
      (hδ.trans_le hδt) l s u σ r j b hb hv L
  rw [← heq] at he
  exact he

end HighDimensionalNeumannPolya
