module

public import HighDimensionalNeumannPolya.UniformRawAngularDiagonalSignedCountEstimate
public import HighDimensionalNeumannPolya.RawAngularDiagonalSignedTwoThresholdStrip
public import HighDimensionalNeumannPolya.UniformDensityTwoThresholdCountEstimate

/-!
Two-threshold bounds for the actual whole signed density counts with raw
angular weights. Only the actual numerator has radial source support.
All constants precede the dimension, domain, density, partition and thresholds.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1500000

theorem uniform_density_ordinaryDiagonalSignedCount_rawAngular_twoThreshold_estimate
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
                (∀ k : ℕ, k ≤ N + 1 →
                  densityDerivativeL1 (fun z => (ρ z : ℂ)) k ≤ D) →
                ∀ U ∈ Ioc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y →
                  x ∉ tsupport ρ → y ∉ tsupport ρ →
                    ∀ t l σ Λ₁ Λ₂ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
                      0 ≤ l → l ≤ 2 → Λ₀ ≤ Λ₁ → Λ₀ ≤ Λ₂ → 0 ≤ M → 0 ≤ M' →
                        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                          ∀ j : Fin d, |σ| = 1 → U ≤ ε * decayWeight j.val →
                            (∀ z ∈ Icc x y, |z| ≤ ε * decayWeight j.val) →
                              ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                                ∀ hvb : ∀ z, |b z| ≤ 1, (∀ z, ‖fderiv ℝ b z‖ ≤ M) →
                                  (∀ z, b z ≠ 0 → 1 / 25 ≤ σ * z j) →
                                    ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                      PhysicalBandSupported w b →
                                        ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                          ∀ ι : Type*, ∀ s : Finset ι,
                                            ∀ g : ι → Point d → ℝ,
                                              ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                                ∀ hvg : ∀ m z, |g m z| ≤ 1,
                                                  (∀ m z, ‖fderiv ℝ (g m) z‖ ≤ M') →
                                                    (∀ z, ∑ m ∈ s, g m z * g m z = 1) →
                                                      let V := fun m => angularBoundedSymbol
                                                        (g m) (hg m) (hvg m)
                                                      |ordinaryDiagonalSignedDensityCountDifference
                                                        Ω hfinite ε ha (hδ.trans_le hδt) s V
                                                          l r j σ b hb hvb Λ₁ ρ (Icc x y) -
                                                        ordinaryDiagonalSignedDensityCountDifference
                                                          Ω hfinite ε ha (hδ.trans_le hδt) s V
                                                            l r j σ b hb hvb Λ₂ ρ (Icc x y)| ≤
                                                        (|Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C * D *
                                                          (1 + (s.card : ℝ)) ^ 2 *
                                                            (1 + (M + M')) ^ 20 *
                                                              Real.exp (-sourceColumnWordRate ε *
                                                                (n : ℝ)) *
                                                                  relativeHeatMass Ω hfinite) *
                                                                    (U ^ (N + 1))⁻¹ *
                                                                      (U ^ (N - 21 + 1) /
                                                                        ((N - 21 : ℕ) + 1 : ℝ)) := by
  obtain ⟨C₁, hC₁, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryDiagonalSignedLog_rawAngular_twoThreshold_estimate ε ha hδ hT hΛ₀ hε hεδ
  obtain ⟨C₂, hC₂, hbnd⟩ :=
    exists_uniform_density_twoBoundary_bound hχ hR hcut hχtop N 21 hN
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂.le, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos ρ hρ hc D hD hder U hU x y hxy hleft hright
    t l σ Λ₁ Λ₂ M M' hδt htT hl hl2 h₁ h₂ hM hM' r hr j hσ hUε hsub b hb hvb hdb
      hang v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
  dsimp only
  let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
  have hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((V m).symbol ξ) = (V m).symbol ξ :=
    fun _ _ _ => Complex.conj_ofReal _
  let B := |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C₁ * (1 + (s.card : ℝ)) ^ 2 *
    (1 + (M + M')) ^ 20 * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
      relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
    dsimp only [B]
    positivity
  have hdif : ∀ L : ℝ, 0 < L → ∀ z ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
      DifferentiableAt ℂ
        (ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
          s V l r j σ b hb hvb L) ((z : ℂ) + Complex.I * u) := by
    intro L hL z hz u hu
    exact ordinaryDiagonalSignedLogAnalyticDifference_rawAngular_differentiable Ω hfinite ε
      ha hδ hδt s V hvreal hl hl2 hL hε hεδ r hr j hσ (hsub z hz) hu.1
        (hu.2.trans hUε) b hb hvb hang
  have hlim : ∀ L : ℝ, 0 < L →
      Tendsto (fun u : ℝ => ∫ z in Icc x y,
        (realDensityAlmostAnalyticExtension ρ χ N U ((z : ℂ) + Complex.I * u) *
          ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
            s V l r j σ b hb hvb L ((z : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
        (𝓝 (ordinaryDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
          s V l r j σ b hb hvb L ρ (Icc x y))) := by
    intro L hL
    exact ordinaryDiagonalSignedLogAnalyticDifference_rawAngular_almostAnalytic_boundary
      Ω hfinite ε ha hδ hδt s V hvreal hl hl2 hεpos hε hεδ r hr j hσ hL b hb hvb
        hang isCompact_Icc hsub hρ hχ hU.1 hR N hcut
  have he := hbnd ρ hρ hc D hD hder U hU x y hxy hleft hright B hB
    (ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
      s V l r j σ b hb hvb Λ₁)
    (ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
      s V l r j σ b hb hvb Λ₂)
    (hdif Λ₁ (hΛ₀.trans_le h₁)) (hdif Λ₂ (hΛ₀.trans_le h₂))
    (by
      intro u hu z hz
      have h := h₀ d hdim Ω hfinite hpos t l z u σ M M' hδt htT hl hl2 hu.1 hM hM'
        r hr j hσ (hsub z hz) (hu.2.trans hUε) b hb hvb hdb hang
          v w hbv hbw n hnv hnw ι s g hg hvg hdg hs Λ₁ Λ₂ h₁ h₂
      exact h.trans_eq (by dsimp only [B]; ac_rfl))
    _ _ (hlim Λ₁ (hΛ₀.trans_le h₁)) (hlim Λ₂ (hΛ₀.trans_le h₂))
  exact he.trans_eq (by dsimp only [B]; ac_rfl)

theorem uniform_density_centralDiagonalSignedCount_rawAngular_twoThreshold_estimate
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
                (∀ k : ℕ, k ≤ N + 1 →
                  densityDerivativeL1 (fun z => (ρ z : ℂ)) k ≤ D) →
                ∀ U ∈ Ioc (0 : ℝ) (1 / 2), ∀ x y : ℝ, x ≤ y →
                  x ∉ tsupport ρ → y ∉ tsupport ρ → Icc x y ⊆ Icc 0 2 →
                    ∀ t Λ₁ Λ₂ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
                      Λ₀ ≤ Λ₁ → Λ₀ ≤ Λ₂ → 0 ≤ M → 0 ≤ M' →
                        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                          ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                            ∀ hvb : ∀ z, |b z| ≤ 1, (∀ z, ‖fderiv ℝ b z‖ ≤ M) →
                              (∀ z, b z ≠ 0 → ∀ i : Fin d, |z i| ≤ 1 / 5) →
                                ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                  PhysicalBandSupported w b →
                                    ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                      ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                        ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                          ∀ hvg : ∀ m z, |g m z| ≤ 1,
                                            (∀ m z, ‖fderiv ℝ (g m) z‖ ≤ M') →
                                              (∀ z, ∑ m ∈ s, g m z * g m z = 1) →
                                                let V := fun m => angularBoundedSymbol
                                                  (g m) (hg m) (hvg m)
                                                |centralDiagonalSignedDensityCountDifference
                                                  Ω hfinite ε ha (hδ.trans_le hδt) s V
                                                    r b hb hvb Λ₁ ρ (Icc x y) -
                                                  centralDiagonalSignedDensityCountDifference
                                                    Ω hfinite ε ha (hδ.trans_le hδt) s V
                                                      r b hb hvb Λ₂ ρ (Icc x y)| ≤
                                                  (|Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C * D *
                                                    (1 + (s.card : ℝ)) ^ 2 *
                                                      (1 + (M + M')) ^ 20 *
                                                        Real.exp (-sourceColumnWordRate ε *
                                                          (n : ℝ)) * relativeHeatMass Ω hfinite) *
                                                            (U ^ (N + 1))⁻¹ *
                                                              (U ^ (N - 21 + 1) /
                                                                ((N - 21 : ℕ) + 1 : ℝ)) := by
  obtain ⟨C₁, hC₁, d₀, hd₀, h₀⟩ :=
    uniform_centralDiagonalSignedLog_rawAngular_twoThreshold_estimate ε ha hδ hT hΛ₀ hε
  obtain ⟨C₂, hC₂, hbnd⟩ :=
    exists_uniform_density_twoBoundary_bound hχ hR hcut hχtop N 21 hN
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂.le, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos ρ hρ hc D hD hder U hU x y hxy hleft hright hsub
    t Λ₁ Λ₂ M M' hδt htT h₁ h₂ hM hM' r hr b hb hvb hdb hang v w hbv hbw
      n hnv hnw ι s g hg hvg hdg hs
  dsimp only
  let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
  have hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((V m).symbol ξ) = (V m).symbol ξ :=
    fun _ _ _ => Complex.conj_ofReal _
  let B := |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C₁ * (1 + (s.card : ℝ)) ^ 2 *
    (1 + (M + M')) ^ 20 * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
      relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
    dsimp only [B]
    positivity
  have hdif : ∀ L : ℝ, 0 < L → ∀ z ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
      DifferentiableAt ℂ
        (centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
          s V r b hb hvb L) ((z : ℂ) + Complex.I * u) := by
    intro L hL z hz u hu
    exact centralDiagonalSignedLogAnalyticDifference_rawAngular_differentiable Ω hfinite ε
      (by omega) ha hδ hδt s V hvreal (hsub hz).1 (hsub hz).2 hL hε hu.1
        (hu.2.trans hU.2) r hr b hb hvb hang
  have hlim : ∀ L : ℝ, 0 < L →
      Tendsto (fun u : ℝ => ∫ z in Icc x y,
        (realDensityAlmostAnalyticExtension ρ χ N U ((z : ℂ) + Complex.I * u) *
          centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
            s V r b hb hvb L ((z : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
        (𝓝 (centralDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
          s V r b hb hvb L ρ (Icc x y))) := by
    intro L hL
    exact centralDiagonalSignedLogAnalyticDifference_rawAngular_almostAnalytic_boundary
      Ω hfinite ε (by omega) ha hδ hδt s V hvreal hε r hr hL b hb hvb hang
        isCompact_Icc hsub hρ hχ hU.1 hR N hcut
  have he := hbnd ρ hρ hc D hD hder U ⟨hU.1, hU.2.trans (by norm_num)⟩
    x y hxy hleft hright B hB
    (centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
      s V r b hb hvb Λ₁)
    (centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
      s V r b hb hvb Λ₂)
    (hdif Λ₁ (hΛ₀.trans_le h₁)) (hdif Λ₂ (hΛ₀.trans_le h₂))
    (by
      intro u hu z hz
      have h := h₀ d hdim Ω hfinite hpos t z u M M' hδt htT (hsub hz).1 (hsub hz).2
        hu.1 (hu.2.trans hU.2) hM hM' r hr b hb hvb hdb hang
          v w hbv hbw n hnv hnw ι s g hg hvg hdg hs Λ₁ Λ₂ h₁ h₂
      exact h.trans_eq (by dsimp only [B]; ac_rfl))
    _ _ (hlim Λ₁ (hΛ₀.trans_le h₁)) (hlim Λ₂ (hΛ₀.trans_le h₂))
  exact he.trans_eq (by dsimp only [B]; ac_rfl)

end HighDimensionalNeumannPolya
