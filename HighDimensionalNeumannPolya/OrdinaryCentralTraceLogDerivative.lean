module

public import HighDimensionalNeumannPolya.ScalarSpectralLogDerivative
public import HighDimensionalNeumannPolya.OrdinaryCentralTraceLog

/-!
The manuscript's combined logarithm and spectral derivative bound for both
literal continued families. Constants and thresholds precede all boundary
and angular parameters, and all scalar and operator branch premises are
discharged by the actual source constructions.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1200000

theorem uniform_ordinarySigned_traceLog_analytic_estimate (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
      ∀ d : ℕ, ∀ hdim : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l u σ Λ M : ℝ, ∀ hδt : δ ≤ t, ∀ htT : t ≤ T,
              ∀ hl : 0 ≤ l, ∀ hl2 : l ≤ 2, ∀ hu : 0 < u,
                ∀ hΛ : Λ₀ ≤ Λ, ∀ hM : 0 ≤ M,
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ j : Fin d, ∀ hσ : |σ| = 1, ∀ huε : u ≤ ε * decayWeight j.val,
                      ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                        ∀ hv : ∀ y, |b y| ≤ 1, ∀ hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                          ∀ hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j,
                            (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                              ∀ s w : Finset (Fin d), PhysicalBandSupported s b →
                                PhysicalBandSupported w b →
                                  ∀ n : ℕ, n ≤ s.card → n ≤ w.card →
                                    ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                                      let hd2 : 2 ≤ d := by omega
                                      let J := ordinaryInverseRootSourceFactor hd2 ε hδ hδt htT
                                        hl hl2 hε hεδ r hr j hσ hu huε
                                      let ν := controlledSignedNu ε ha t b hM hb hv hd J
                                      let A := ordinarySignedAnalyticFamily Ω hfinite ε ha
                                        (hδ.trans_le hδt) l r j σ (angularBoundedSymbol b hb hv)
                                          (Complex.I * u)
                                      let f := spectralTraceLogDifference A ν.symbol.symbol
                                        (domainVolume (Ω : Set (Point d)))
                                      ‖f Λ‖ + Λ * ‖deriv f Λ‖ ≤
                                        Λ⁻¹ * C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
                                          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                            relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, d₀, hd₀, h₀⟩ :=
    uniform_ordinarySigned_resolvent_trace_estimate ε ha hδ hT hΛ₀ hε hεδ
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l u σ Λ M hδt htT hl hl2 hu hΛ hM r hr j hσ huε
    b hb hv hd hang hsource s w hbs hbw n hns hnw τ hτ
  have hd2 : 2 ≤ d := by omega
  let J := ordinaryInverseRootSourceFactor hd2 ε hδ hδt htT hl hl2 hε hεδ
    r hr j hσ hu huε
  let ν := controlledSignedNu ε ha t b hM hb hv hd J
  let A := ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
    l r j σ (angularBoundedSymbol b hb hv) (Complex.I * u)
  have hA := controlledOrdinarySignedNumerator_eq_analytic hd2 Ω hfinite hτ ε ha hδ hδt
    htT hl hl2 hε hεδ hM r hr j hσ hu huε b hb hv hd hsource
  have hunit : ∀ L : ℝ, 0 < L → IsUnit (1 - (L⁻¹ : ℂ) • A.operator) := by
    intro L hL
    have h := (controlledOrdinarySignedNumerator_resolvent hd2 Ω hfinite hτ ε ha hδ hδt
      htT hl hl2 hL hε hεδ hM r hr j hσ hu huε b hb hv hd hsource hang).1
    rw [hA] at h
    exact h
  obtain ⟨hc, K, hK, hsupp⟩ := supportedComplexSourceFactor_symbol_compact ν
  have hno : ∀ ξ, NoPositiveRealValue (ν.symbol.symbol ξ) := by
    intro ξ
    exact physicalOrdinarySignedNu_noPositiveRealValue ε hδ hδt hl hε hεδ r hr
      j hσ hu huε b hang (physicalMomentum ξ)
  have herror : ∀ L : ℝ, Λ₀ ≤ L →
      ‖scalarRelativeResolventTraceError A ν.symbol.symbol
        (domainVolume (Ω : Set (Point d))) L‖ ≤
        L⁻¹ * (C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite) := by
    intro L hL
    have he := h₀ d hdim Ω hfinite hpos t l u σ L M hδt htT hl hl2 hu hL hM
      r hr j hσ huε b hb hv hd hang hsource s w hbs hbw n hns hnw τ hτ
    have hh := he.relative_error_bound A ν.symbol.symbol hA (fun _ => rfl)
    exact hh.trans_eq (by ring)
  exact (spectralTraceLogDifference_analytic_norm_le A hc hK hsupp hno
    (domainVolume (Ω : Set (Point d))) hΛ₀ hΛ hunit herror).trans_eq (by ring)

theorem uniform_centralSigned_traceLog_analytic_estimate (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
      ∀ d : ℕ, ∀ hdim : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t s u Λ M : ℝ, ∀ hδt : δ ≤ t, ∀ htT : t ≤ T,
              ∀ hs : 0 ≤ s, ∀ hs2 : s ≤ 2, ∀ hu : 0 < u, ∀ hu2 : u ≤ 1 / 2,
                ∀ hΛ : Λ₀ ≤ Λ, ∀ hM : 0 ≤ M,
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                      ∀ hv : ∀ y, |b y| ≤ 1, ∀ hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                        ∀ hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5,
                          (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                            ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                              PhysicalBandSupported w b →
                                ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                  ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                                    let hd2 : 2 ≤ d := by omega
                                    let huabs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu]
                                    let J := centralInverseRootSourceFactor hd2 ε hδ hδt htT
                                      hs hs2 (hε.trans (by norm_num)) r hr huabs
                                    let ν := controlledSignedNu ε ha t b hM hb hv hd J
                                    let A := centralSignedAnalyticFamily Ω hfinite ε ha
                                      (hδ.trans_le hδt) r (angularBoundedSymbol b hb hv)
                                        ((s : ℂ) + Complex.I * u)
                                    let f := spectralTraceLogDifference A ν.symbol.symbol
                                      (domainVolume (Ω : Set (Point d)))
                                    ‖f Λ‖ + Λ * ‖deriv f Λ‖ ≤
                                      Λ⁻¹ * C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
                                        Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                          relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, d₀, hd₀, h₀⟩ :=
    uniform_centralSigned_resolvent_trace_estimate ε ha hδ hT hΛ₀ hε
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t s u Λ M hδt htT hs hs2 hu hu2 hΛ hM r hr
    b hb hv hd hang hsource v w hbv hbw n hnv hnw τ hτ
  have hd2 : 2 ≤ d := by omega
  have huabs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu]
  let J := centralInverseRootSourceFactor hd2 ε hδ hδt htT hs hs2
    (hε.trans (by norm_num)) r hr huabs
  let ν := controlledSignedNu ε ha t b hM hb hv hd J
  let A := centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
    r (angularBoundedSymbol b hb hv) ((s : ℂ) + Complex.I * u)
  have hA := controlledCentralSignedNumerator_eq_analytic hd2 Ω hfinite hτ ε ha hδ hδt
    htT hs hs2 (hε.trans (by norm_num)) huabs hM r hr b hb hv hd hsource
  have hunit : ∀ L : ℝ, 0 < L → IsUnit (1 - (L⁻¹ : ℂ) • A.operator) := by
    intro L hL
    have h := (controlledCentralSignedNumerator_resolvent hd2 Ω hfinite hτ ε ha hδ hδt
      htT hs hs2 hL hε hu hu2 hM r hr b hb hv hd hsource hang).1
    rw [hA] at h
    exact h
  obtain ⟨hc, K, hK, hsupp⟩ := supportedComplexSourceFactor_symbol_compact ν
  have hno : ∀ ξ, NoPositiveRealValue (ν.symbol.symbol ξ) := by
    intro ξ
    exact physicalCentralSignedNu_noPositiveRealValue ε (by omega) a t s hu r b hang
      (physicalMomentum ξ)
  have herror : ∀ L : ℝ, Λ₀ ≤ L →
      ‖scalarRelativeResolventTraceError A ν.symbol.symbol
        (domainVolume (Ω : Set (Point d))) L‖ ≤
        L⁻¹ * (C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite) := by
    intro L hL
    have he := h₀ d hdim Ω hfinite hpos t s u L M hδt htT hs hs2 hu hu2 hL hM
      r hr b hb hv hd hang hsource v w hbv hbw n hnv hnw τ hτ
    have hh := he.relative_error_bound A ν.symbol.symbol hA (fun _ => rfl)
    exact hh.trans_eq (by ring)
  exact (spectralTraceLogDifference_analytic_norm_le A hc hK hsupp hno
    (domainVolume (Ω : Set (Point d))) hΛ₀ hΛ hunit herror).trans_eq (by ring)

end HighDimensionalNeumannPolya
