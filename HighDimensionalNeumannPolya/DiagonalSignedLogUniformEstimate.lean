module

public import HighDimensionalNeumannPolya.DiagonalSignedLogDifference
public import HighDimensionalNeumannPolya.ShiftedDiagonalSignedResolvent
public import HighDimensionalNeumannPolya.ScalarSpectralLogDerivative

/-!
Uniform logarithm and actual spectral parameter derivative estimates
for the whole ordinary and central signed diagonal operators.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1800000

theorem uniform_ordinaryShiftedDiagonalSignedLogAnalyticDifference_rawAngular_estimate (ε : ℝ≥0)
    {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l x u σ Λ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
              0 ≤ l → l ≤ 2 → 0 < u → Λ₀ ≤ Λ → 0 ≤ M → 0 ≤ M' →
                ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                  ∀ j : Fin d, |σ| = 1 → |x| ≤ ε * decayWeight j.val →
                    u ≤ ε * decayWeight j.val →
                      ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                        ∀ hvb : ∀ y, |b y| ≤ 1, (∀ y, ‖fderiv ℝ b y‖ ≤ M) →
                          (∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) →
                              ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                PhysicalBandSupported w b →
                                  ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                    ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                      ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                        ∀ hvg : ∀ m y, |g m y| ≤ 1,
                                          (∀ m y, ‖fderiv ℝ (g m) y‖ ≤ M') →
                                            (∀ y, ∑ m ∈ s, g m y * g m y = 1) →
                                              let V := fun m => angularBoundedSymbol (g m)
                                                (hg m) (hvg m)
                                              let f := fun L : ℝ =>
                                                ordinaryDiagonalSignedLogAnalyticDifference Ω
                                                  hfinite ε ha (hδ.trans_le hδt) s V
                                                    l r j σ b hb hvb L ((x : ℂ) + Complex.I * u)
                                              ‖f Λ‖ + Λ * ‖deriv f Λ‖ ≤
                                                Λ⁻¹ * C * (1 + (s.card : ℝ)) ^ 2 *
                                                  (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
                                                    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                      relativeHeatMass Ω hfinite := by
  obtain ⟨C_H, C, _hC_H, hC, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryShiftedDiagonalSigned_rawAngular_resolvent_estimates ε ha hδ hT hΛ₀ hε hεδ
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l x u σ Λ M M' hδt htT hl hl2 hu hΛ hM hM'
    r hr j hσ hx huε b hb hvb hdb hang v w hbv hbw n hnv hnw
      ι s g hg hvg hdg hs
  have hd2 : 2 ≤ d := by omega
  let J := ordinaryShiftedInverseRootSourceFactor hd2 ε hδ hδt htT hl hl2 hε hεδ
    r hr j hσ hx hu huε
  let ν := controlledSignedNu ε ha t b hM hb hvb hdb J
  let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
  let Z := originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt)
  let A := ordinaryDiagonalAnalyticFamily Z s V ε t l r j σ
    (angularBoundedSymbol b hb hvb) ((x : ℂ) + Complex.I * u)
  have hsource := radialSourceMaskSymbol_mul_originalNumerator Ω ε ha (hδ.trans_le hδt)
  have hright := originalNumerator_mul_radialSourceMaskSymbol Ω ε ha (hδ.trans_le hδt)
  have hA := ordinaryDiagonalAnalyticFamily_sourceSupported_eq Z s V ε ha hsource hright
    hδ hδt hl hε hεδ r hr j hσ hx hu.le huε (angularBoundedSymbol b hb hvb)
  dsimp only [Z, V, originalSignedTraceNumerator_operator] at hA
  have hunit : ∀ L : ℝ, 0 < L → IsUnit (1 - (L⁻¹ : ℂ) • A.operator) := by
    intro L _hL
    exact (ordinaryDiagonalAnalyticFamily_sourceSupported_resolvent Z
      (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt))
      s V (fun _ _ _ => Complex.conj_ofReal _) ε (Λ := L) ha hsource
      hδ hδt hl hl2 hε hεδ r hr j hσ hx hu huε (angularBoundedSymbol b hb hvb)
      (angularBoundedSymbol_real b hb hvb)
      (angularBoundedSymbol_ordinary_support b hb hvb j σ hang)).1
  obtain ⟨hc, K, hK, hsupp⟩ := supportedComplexSourceFactor_symbol_compact ν
  have hno : ∀ ξ, NoPositiveRealValue (ν.symbol.symbol ξ) := by
    intro ξ
    exact physicalOrdinaryShiftedSignedNu_noPositiveRealValue ε hδ hδt hl hε hεδ
      r hr j hσ hx hu huε a b hang (physicalMomentum ξ)
  have herror : ∀ L : ℝ, Λ₀ ≤ L →
      ‖scalarRelativeResolventTraceError A ν.symbol.symbol
        (domainVolume (Ω : Set (Point d))) L‖ ≤
        L⁻¹ * (C * (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite) := by
    intro L hL
    have he := (h₀ d hdim Ω hfinite hpos t l x u σ L M M' hδt htT hl hl2 hu hL hM hM'
      r hr j hσ hx huε b hb hvb hdb hang v w hbv hbw n hnv hnw
        ι s g hg hvg hdg hs).2
    have hh := he.2.2
    rw [he.2.1, ← hA] at hh
    exact hh.trans_eq (by ac_rfl)
  have he := (spectralTraceLogDifference_analytic_norm_le A hc hK hsupp hno
    (domainVolume (Ω : Set (Point d))) hΛ₀ hΛ hunit herror).trans_eq (by
      show Λ⁻¹ * (2 * (C * (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
        u⁻¹ ^ 21 * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
          relativeHeatMass Ω hfinite)) =
        Λ⁻¹ * (2 * C) * (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
          u⁻¹ ^ 21 * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
            relativeHeatMass Ω hfinite
      ac_rfl)
  have heq : (fun L : ℝ => ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) s V l r j σ b hb hvb L ((x : ℂ) + Complex.I * u)) =
      spectralTraceLogDifference A ν.symbol.symbol (domainVolume (Ω : Set (Point d))) := by
    funext L
    exact ordinaryDiagonalSignedLogAnalyticDifference_shifted_eq Ω hfinite ε ha
      (hδ.trans_le hδt) s V l x u σ r j b hb hvb L
  rw [← heq] at he
  exact he

theorem uniform_centralDiagonalSignedLogAnalyticDifference_rawAngular_estimate (ε : ℝ≥0)
    {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t x u Λ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
              0 ≤ x → x ≤ 2 → 0 < u → u ≤ 1 / 2 → Λ₀ ≤ Λ → 0 ≤ M → 0 ≤ M' →
                ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                  ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                    ∀ hvb : ∀ y, |b y| ≤ 1, (∀ y, ‖fderiv ℝ b y‖ ≤ M) →
                      (∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) →
                          ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                            PhysicalBandSupported w b →
                              ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                  ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                    ∀ hvg : ∀ m y, |g m y| ≤ 1,
                                      (∀ m y, ‖fderiv ℝ (g m) y‖ ≤ M') →
                                        (∀ y, ∑ m ∈ s, g m y * g m y = 1) →
                                          let V := fun m => angularBoundedSymbol (g m)
                                            (hg m) (hvg m)
                                          let f := fun L : ℝ =>
                                            centralDiagonalSignedLogAnalyticDifference Ω
                                              hfinite ε ha (hδ.trans_le hδt) s V
                                                r b hb hvb L ((x : ℂ) + Complex.I * u)
                                          ‖f Λ‖ + Λ * ‖deriv f Λ‖ ≤
                                            Λ⁻¹ * C * (1 + (s.card : ℝ)) ^ 2 *
                                              (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
                                                Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                  relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, d₀, hd₀, h₀⟩ :=
    uniform_centralDiagonalSigned_rawAngular_resolvent_trace ε ha hδ hT hΛ₀ hε
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t x u Λ M M' hδt htT hx hx2 hu hu2 hΛ hM hM'
    r hr b hb hvb hdb hang v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
  have hd2 : 2 ≤ d := by omega
  have huabs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu]
  let J := centralInverseRootSourceFactor hd2 ε hδ hδt htT hx hx2
    (hε.trans (by norm_num)) r hr huabs
  let ν := controlledSignedNu ε ha t b hM hb hvb hdb J
  let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
  let Z := originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt)
  let A := centralDiagonalAnalyticFamily Z s V ε t r
    (angularBoundedSymbol b hb hvb) ((x : ℂ) + Complex.I * u)
  have hsource := radialSourceMaskSymbol_mul_originalNumerator Ω ε ha (hδ.trans_le hδt)
  have hright := originalNumerator_mul_radialSourceMaskSymbol Ω ε ha (hδ.trans_le hδt)
  have hA := centralDiagonalAnalyticFamily_sourceSupported_eq Z s V ε ha hsource hright
    hδ hδt hx r hr (angularBoundedSymbol b hb hvb) u
  dsimp only [Z, V, originalSignedTraceNumerator_operator] at hA
  have hunit : ∀ L : ℝ, 0 < L → IsUnit (1 - (L⁻¹ : ℂ) • A.operator) := by
    intro L _hL
    exact (centralDiagonalAnalyticFamily_sourceSupported_resolvent Z
      (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt))
      s V (fun _ _ _ => Complex.conj_ofReal _) ε (by omega) (Λ := L) ha hsource
      hδ hδt hx hx2 hε hu hu2 r hr (angularBoundedSymbol b hb hvb)
      (angularBoundedSymbol_real b hb hvb) (angularBoundedSymbol_central_support b hb hvb hang)).1
  obtain ⟨hc, K, hK, hsupp⟩ := supportedComplexSourceFactor_symbol_compact ν
  have hno : ∀ ξ, NoPositiveRealValue (ν.symbol.symbol ξ) := by
    intro ξ
    exact physicalCentralSignedNu_noPositiveRealValue ε (by omega) a t x hu r b hang
      (physicalMomentum ξ)
  have herror : ∀ L : ℝ, Λ₀ ≤ L →
      ‖scalarRelativeResolventTraceError A ν.symbol.symbol
        (domainVolume (Ω : Set (Point d))) L‖ ≤
        L⁻¹ * (C * (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite) := by
    intro L hL
    have he := h₀ d hdim Ω hfinite hpos t x u L M M' hδt htT hx hx2 hu hu2 hL hM hM'
      r hr b hb hvb hdb hang v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
    have hh := he.2.2
    rw [he.2.1, ← hA] at hh
    exact hh.trans_eq (by ac_rfl)
  have he := (spectralTraceLogDifference_analytic_norm_le A hc hK hsupp hno
    (domainVolume (Ω : Set (Point d))) hΛ₀ hΛ hunit herror).trans_eq (by
      show Λ⁻¹ * (2 * (C * (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
        u⁻¹ ^ 21 * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
          relativeHeatMass Ω hfinite)) =
        Λ⁻¹ * (2 * C) * (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
          u⁻¹ ^ 21 * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
            relativeHeatMass Ω hfinite
      ac_rfl)
  have heq : (fun L : ℝ => centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) s V r b hb hvb L ((x : ℂ) + Complex.I * u)) =
      spectralTraceLogDifference A ν.symbol.symbol (domainVolume (Ω : Set (Point d))) := by
    funext L
    exact centralDiagonalSignedLogAnalyticDifference_upper_eq Ω hfinite ε ha
      (hδ.trans_le hδt) s V x u r b hb hvb L
  rw [← heq] at he
  exact he

theorem uniform_ordinaryShiftedDiagonalSignedLogAnalyticDifference_estimate (ε : ℝ≥0)
    {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l x u σ Λ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
              0 ≤ l → l ≤ 2 → 0 < u → Λ₀ ≤ Λ → 0 ≤ M → 0 ≤ M' →
                ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                  ∀ j : Fin d, |σ| = 1 → |x| ≤ ε * decayWeight j.val →
                    u ≤ ε * decayWeight j.val →
                      ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                        ∀ hvb : ∀ y, |b y| ≤ 1, (∀ y, ‖fderiv ℝ b y‖ ≤ M) →
                          (∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) →
                            (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                              ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                PhysicalBandSupported w b →
                                  ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                    ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                      ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                        ∀ hvg : ∀ m y, |g m y| ≤ 1,
                                          (∀ m y, ‖fderiv ℝ (g m) y‖ ≤ M') →
                                            (∀ y, ∑ m ∈ s, g m y * g m y = 1) →
                                              let V := fun m => angularBoundedSymbol (g m)
                                                (hg m) (hvg m)
                                              let f := fun L : ℝ =>
                                                ordinaryDiagonalSignedLogAnalyticDifference Ω
                                                  hfinite ε ha (hδ.trans_le hδt) s V
                                                    l r j σ b hb hvb L ((x : ℂ) + Complex.I * u)
                                              ‖f Λ‖ + Λ * ‖deriv f Λ‖ ≤
                                                Λ⁻¹ * C * (1 + (s.card : ℝ)) ^ 2 *
                                                  (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
                                                    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                      relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryShiftedDiagonalSignedLogAnalyticDifference_rawAngular_estimate
      ε ha hδ hT hΛ₀ hε hεδ
  refine ⟨C, hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l x u σ Λ M M' hδt htT hl hl2 hu hΛ hM hM'
    r hr j hσ hx huε b hb hvb hdb hang _hsource v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
  exact h₀ d hdim Ω hfinite hpos t l x u σ Λ M M' hδt htT hl hl2 hu hΛ hM hM'
    r hr j hσ hx huε b hb hvb hdb hang v w hbv hbw n hnv hnw ι s g hg hvg hdg hs

theorem uniform_centralDiagonalSignedLogAnalyticDifference_estimate (ε : ℝ≥0)
    {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t x u Λ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
              0 ≤ x → x ≤ 2 → 0 < u → u ≤ 1 / 2 → Λ₀ ≤ Λ → 0 ≤ M → 0 ≤ M' →
                ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                  ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                    ∀ hvb : ∀ y, |b y| ≤ 1, (∀ y, ‖fderiv ℝ b y‖ ≤ M) →
                      (∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) →
                        (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                          ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                            PhysicalBandSupported w b →
                              ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                  ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                    ∀ hvg : ∀ m y, |g m y| ≤ 1,
                                      (∀ m y, ‖fderiv ℝ (g m) y‖ ≤ M') →
                                        (∀ y, ∑ m ∈ s, g m y * g m y = 1) →
                                          let V := fun m => angularBoundedSymbol (g m)
                                            (hg m) (hvg m)
                                          let f := fun L : ℝ =>
                                            centralDiagonalSignedLogAnalyticDifference Ω
                                              hfinite ε ha (hδ.trans_le hδt) s V
                                                r b hb hvb L ((x : ℂ) + Complex.I * u)
                                          ‖f Λ‖ + Λ * ‖deriv f Λ‖ ≤
                                            Λ⁻¹ * C * (1 + (s.card : ℝ)) ^ 2 *
                                              (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
                                                Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                  relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, d₀, hd₀, h₀⟩ :=
    uniform_centralDiagonalSignedLogAnalyticDifference_rawAngular_estimate ε ha hδ hT hΛ₀ hε
  refine ⟨C, hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t x u Λ M M' hδt htT hx hx2 hu hu2 hΛ hM hM'
    r hr b hb hvb hdb hang _hsource v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
  exact h₀ d hdim Ω hfinite hpos t x u Λ M M' hδt htT hx hx2 hu hu2 hΛ hM hM'
    r hr b hb hvb hdb hang v w hbv hbw n hnv hnw ι s g hg hvg hdg hs

end HighDimensionalNeumannPolya
