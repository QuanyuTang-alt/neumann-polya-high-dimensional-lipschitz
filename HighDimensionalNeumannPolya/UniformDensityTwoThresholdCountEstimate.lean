module

public import HighDimensionalNeumannPolya.UniformDensityCountEstimate
public import HighDimensionalNeumannPolya.OriginalTwoThresholdStripEstimate

/-!
The actual two-threshold count estimates are uniform over the density
and its finite derivative L1 budget. Both original boundary limits and
holomorphy are discharged, retaining the exact threshold difference.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_density_ordinarySignedCount_twoThreshold_estimate
    (ε : ℝ≥0) {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {R : ℝ} (hR : 0 < R) (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1)
    (hχtop : χ 1 = 0) (N : ℕ) (hN : 21 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
          0 < volume (Ω : Set (Point d)) →
            ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
              ∀ D : ℝ, 0 ≤ D →
                (∀ a : ℕ, a ≤ N + 1 →
                  densityDerivativeL1 (fun s => (ρ s : ℂ)) a ≤ D) →
                ∀ U ∈ Ioc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y →
                  x ∉ tsupport ρ → y ∉ tsupport ρ →
                    ∀ t l σ Λ₁ Λ₂ M : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
                      0 ≤ l → l ≤ 2 → Λ₀ ≤ Λ₁ → Λ₀ ≤ Λ₂ → 0 ≤ M →
                        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                          ∀ j : Fin d, |σ| = 1 → U ≤ ε * decayWeight j.val →
                            (∀ s ∈ Icc x y, |s| ≤ ε * decayWeight j.val) →
                              ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                                ∀ hv : ∀ z, |b z| ≤ 1, (∀ z, ‖fderiv ℝ b z‖ ≤ M) →
                                  (∀ z, b z ≠ 0 → 1 / 25 ≤ σ * z j) →
                                    (∀ z, physicalXSymbol ε ((d : ℝ) / 2) t z ≤ 0 →
                                      b z = 0) →
                                      ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                        PhysicalBandSupported w b →
                                          ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                            |ordinarySignedDensityCountDifference Ω hfinite
                                              ε ha (hδ.trans_le hδt) l r j σ b hb hv Λ₁
                                                ρ (Icc x y) -
                                              ordinarySignedDensityCountDifference Ω hfinite
                                                ε ha (hδ.trans_le hδt) l r j σ b hb hv Λ₂
                                                  ρ (Icc x y)| ≤
                                              (|Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C * D * (1 + M) ^ 20 *
                                                Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                  relativeHeatMass Ω hfinite) *
                                                    (U ^ (N + 1))⁻¹ *
                                                      (U ^ (N - 21 + 1) /
                                                        ((N - 21 : ℕ) + 1 : ℝ)) := by
  obtain ⟨C₁, hC₁, d₀, hd₀, h₀⟩ :=
    uniform_ordinarySignedLog_twoThreshold_estimate ε ha hδ hT hΛ₀ hε hεδ
  obtain ⟨C₂, hC₂, hbnd⟩ :=
    exists_uniform_density_twoBoundary_bound hχ hR hcut hχtop N 21 hN
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂.le, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos ρ hρ hc D hD hder U hU x y hxy hleft hright
    t l σ Λ₁ Λ₂ M hδt htT hl hl₂ h₁ h₂ hM r hr j hσ hUε hsub b hb hv hd
      hang hsource v w hbv hbw n hnv hnw
  let B := |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C₁ * (1 + M) ^ 20 *
    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
    dsimp only [B]
    positivity
  have hdif : ∀ L : ℝ, 0 < L → ∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
      DifferentiableAt ℂ
        (ordinarySignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
          l r j σ b hb hv L) ((s : ℂ) + Complex.I * u) := by
    intro L hL s hs u hu
    exact ordinarySignedLogAnalyticDifference_shifted_differentiable Ω hfinite ε ha hδ hδt
      hl hl₂ hL hε hεδ r hr j hσ (hsub s hs) hu.1 (hu.2.trans hUε) b hb hv hsource hang
  have hlim : ∀ L : ℝ, 0 < L →
      Tendsto (fun u : ℝ => ∫ s in Icc x y,
        (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) *
          ordinarySignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
            l r j σ b hb hv L ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
        (𝓝 (ordinarySignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
          l r j σ b hb hv L ρ (Icc x y))) := by
    intro L hL
    exact ordinarySignedLogAnalyticDifference_almostAnalytic_boundary Ω hfinite ε ha hδ hδt
      hl hl₂ hεpos hε hεδ r hr j hσ hL b hb hv hsource hang isCompact_Icc
        hsub hρ hχ hU.1 hR N hcut
  have he := hbnd ρ hρ hc D hD hder U hU x y hxy hleft hright B hB
    (ordinarySignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt) l r j σ b hb hv Λ₁)
    (ordinarySignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt) l r j σ b hb hv Λ₂)
    (hdif Λ₁ (hΛ₀.trans_le h₁)) (hdif Λ₂ (hΛ₀.trans_le h₂))
    (by
      intro u hu s hs
      have h := h₀ d hdim Ω hfinite hpos t l s u σ Λ₁ Λ₂ M hδt htT hl hl₂ hu.1 h₁ h₂ hM
        r hr j hσ (hsub s hs) (hu.2.trans hUε) b hb hv hd hang hsource v w hbv hbw n hnv hnw
      exact h.trans_eq (by dsimp only [B]; ring))
    _ _ (hlim Λ₁ (hΛ₀.trans_le h₁)) (hlim Λ₂ (hΛ₀.trans_le h₂))
  exact he.trans_eq (by dsimp only [B]; ring)

theorem uniform_density_centralSignedCount_twoThreshold_estimate
    (ε : ℝ≥0) {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀) (hε : (ε : ℝ) ≤ 1 / 1000)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {R : ℝ} (hR : 0 < R) (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1)
    (hχtop : χ 1 = 0) (N : ℕ) (hN : 21 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
          0 < volume (Ω : Set (Point d)) →
            ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
              ∀ D : ℝ, 0 ≤ D →
                (∀ a : ℕ, a ≤ N + 1 →
                  densityDerivativeL1 (fun s => (ρ s : ℂ)) a ≤ D) →
                ∀ U ∈ Ioc (0 : ℝ) (1 / 2), ∀ x y : ℝ, x ≤ y →
                  x ∉ tsupport ρ → y ∉ tsupport ρ → Icc x y ⊆ Icc 0 2 →
                    ∀ t Λ₁ Λ₂ M : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
                      Λ₀ ≤ Λ₁ → Λ₀ ≤ Λ₂ → 0 ≤ M →
                        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                          ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                            ∀ hv : ∀ z, |b z| ≤ 1, (∀ z, ‖fderiv ℝ b z‖ ≤ M) →
                              (∀ z, b z ≠ 0 → ∀ i : Fin d, |z i| ≤ 1 / 5) →
                                (∀ z, physicalXSymbol ε ((d : ℝ) / 2) t z ≤ 0 → b z = 0) →
                                  ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                    PhysicalBandSupported w b →
                                      ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                        |centralSignedDensityCountDifference Ω hfinite ε ha
                                          (hδ.trans_le hδt) r b hb hv Λ₁ ρ (Icc x y) -
                                          centralSignedDensityCountDifference Ω hfinite ε ha
                                            (hδ.trans_le hδt) r b hb hv Λ₂ ρ (Icc x y)| ≤
                                          (|Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C * D * (1 + M) ^ 20 *
                                            Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                              relativeHeatMass Ω hfinite) *
                                                (U ^ (N + 1))⁻¹ *
                                                  (U ^ (N - 21 + 1) /
                                                    ((N - 21 : ℕ) + 1 : ℝ)) := by
  obtain ⟨C₁, hC₁, d₀, hd₀, h₀⟩ :=
    uniform_centralSignedLog_twoThreshold_estimate ε ha hδ hT hΛ₀ hε
  obtain ⟨C₂, hC₂, hbnd⟩ :=
    exists_uniform_density_twoBoundary_bound hχ hR hcut hχtop N 21 hN
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂.le, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos ρ hρ hc D hD hder U hU x y hxy hleft hright hsub
    t Λ₁ Λ₂ M hδt htT h₁ h₂ hM r hr b hb hv hd hang hsource v w hbv hbw n hnv hnw
  let B := |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C₁ * (1 + M) ^ 20 *
    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
    dsimp only [B]
    positivity
  have hdif : ∀ L : ℝ, 0 < L → ∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
      DifferentiableAt ℂ
        (centralSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt) r b hb hv L)
          ((s : ℂ) + Complex.I * u) := by
    intro L hL s hs u hu
    exact centralSignedLogAnalyticDifference_differentiable Ω hfinite ε (by omega) ha hδ hδt
      (hsub hs).1 (hsub hs).2 hL hε hu.1 (hu.2.trans hU.2) r hr b hb hv hsource hang
  have hlim : ∀ L : ℝ, 0 < L →
      Tendsto (fun u : ℝ => ∫ s in Icc x y,
        (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) *
          centralSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
            r b hb hv L ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
        (𝓝 (centralSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
          r b hb hv L ρ (Icc x y))) := by
    intro L hL
    exact centralSignedLogAnalyticDifference_almostAnalytic_boundary Ω hfinite ε (by omega)
      ha hδ hδt hε r hr hL b hb hv hsource hang isCompact_Icc hsub hρ hχ hU.1 hR N hcut
  have he := hbnd ρ hρ hc D hD hder U ⟨hU.1, hU.2.trans (by norm_num)⟩
    x y hxy hleft hright B hB
    (centralSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt) r b hb hv Λ₁)
    (centralSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt) r b hb hv Λ₂)
    (hdif Λ₁ (hΛ₀.trans_le h₁)) (hdif Λ₂ (hΛ₀.trans_le h₂))
    (by
      intro u hu s hs
      have h := h₀ d hdim Ω hfinite hpos t s u Λ₁ Λ₂ M hδt htT (hsub hs).1 (hsub hs).2
        hu.1 (hu.2.trans hU.2) h₁ h₂ hM r hr b hb hv hd hang hsource v w hbv hbw n hnv hnw
      exact h.trans_eq (by dsimp only [B]; ring))
    _ _ (hlim Λ₁ (hΛ₀.trans_le h₁)) (hlim Λ₂ (hΛ₀.trans_le h₂))
  exact he.trans_eq (by dsimp only [B]; ring)

end HighDimensionalNeumannPolya
