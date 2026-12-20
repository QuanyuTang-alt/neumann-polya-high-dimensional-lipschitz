module

public import HighDimensionalNeumannPolya.UniformDensityBoundaryEstimate
public import HighDimensionalNeumannPolya.ShiftedOrdinaryDensityCountEstimate
public import HighDimensionalNeumannPolya.CentralDensityCountEstimate

/-!
Both original integrated count errors with constants selected before
the smooth compact density and its derivative L1 budget. The actual
logarithmic strip estimate and original boundary limit are discharged.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_density_ordinarySignedCount_estimate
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
                    ∀ t l σ Λ M : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
                      0 ≤ l → l ≤ 2 → Λ₀ ≤ Λ → 0 ≤ M →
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
                                              ε ha (hδ.trans_le hδt) l r j σ b hb hv Λ
                                                ρ (Icc x y)| ≤
                                              (Λ⁻¹ * C * D * (1 + M) ^ 20 *
                                                Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                  relativeHeatMass Ω hfinite) *
                                                    (U ^ (N + 1))⁻¹ *
                                                      (U ^ (N - 21 + 1) /
                                                        ((N - 21 : ℕ) + 1 : ℝ)) := by
  obtain ⟨C₁, hC₁, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryShiftedSignedLogAnalyticDifference_estimate ε ha hδ hT hΛ₀ hε hεδ
  obtain ⟨C₂, hC₂, hbnd⟩ := exists_uniform_density_boundary_bound hχ hR hcut hχtop N 21 hN
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂.le, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos ρ hρ hc D hD hder U hU x y hxy hleft hright
    t l σ Λ M hδt htT hl hl₂ hΛ hM r hr j hσ hUε hsub b hb hv hd hang hsource
      v w hbv hbw n hnv hnw
  have hΛpos := hΛ₀.trans_le hΛ
  let B := Λ⁻¹ * C₁ * (1 + M) ^ 20 *
    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
    dsimp only [B]
    positivity
  have he := hbnd ρ hρ hc D hD hder U hU x y hxy hleft hright B hB
    (ordinarySignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
      l r j σ b hb hv Λ) (by
        intro s hs u hu
        exact ordinarySignedLogAnalyticDifference_shifted_differentiable Ω hfinite ε ha
          hδ hδt hl hl₂ hΛpos hε hεδ r hr j hσ (hsub s hs) hu.1
            (hu.2.trans hUε) b hb hv hsource hang) (by
        intro u hu s hs
        have h := h₀ d hdim Ω hfinite hpos t l s u σ Λ M hδt htT hl hl₂ hu.1 hΛ hM
          r hr j hσ (hsub s hs) (hu.2.trans hUε) b hb hv hd hang hsource
            v w hbv hbw n hnv hnw 1 (by norm_num)
        dsimp only at h
        exact ((le_add_of_nonneg_right (mul_nonneg hΛpos.le (norm_nonneg _))).trans h).trans_eq
          (by dsimp only [B]; ring))
    _ (ordinarySignedLogAnalyticDifference_almostAnalytic_boundary Ω hfinite ε ha hδ hδt
      hl hl₂ hεpos hε hεδ r hr j hσ hΛpos b hb hv hsource hang isCompact_Icc
        hsub hρ hχ hU.1 hR N hcut)
  exact he.trans_eq (by dsimp only [B]; ring)

theorem uniform_density_centralSignedCount_estimate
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
                    ∀ t Λ M : ℝ, ∀ hδt : δ ≤ t, t ≤ T → Λ₀ ≤ Λ → 0 ≤ M →
                      ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                        ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                          ∀ hv : ∀ z, |b z| ≤ 1, (∀ z, ‖fderiv ℝ b z‖ ≤ M) →
                            (∀ z, b z ≠ 0 → ∀ i : Fin d, |z i| ≤ 1 / 5) →
                              (∀ z, physicalXSymbol ε ((d : ℝ) / 2) t z ≤ 0 → b z = 0) →
                                ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                  PhysicalBandSupported w b →
                                    ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                      |centralSignedDensityCountDifference Ω hfinite ε ha
                                        (hδ.trans_le hδt) r b hb hv Λ ρ (Icc x y)| ≤
                                        (Λ⁻¹ * C * D * (1 + M) ^ 20 *
                                          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                            relativeHeatMass Ω hfinite) *
                                              (U ^ (N + 1))⁻¹ *
                                                (U ^ (N - 21 + 1) /
                                                  ((N - 21 : ℕ) + 1 : ℝ)) := by
  obtain ⟨C₁, hC₁, d₀, hd₀, h₀⟩ :=
    uniform_centralSignedLogAnalyticDifference_estimate ε ha hδ hT hΛ₀ hε
  obtain ⟨C₂, hC₂, hbnd⟩ := exists_uniform_density_boundary_bound hχ hR hcut hχtop N 21 hN
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂.le, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos ρ hρ hc D hD hder U hU x y hxy hleft hright hsub
    t Λ M hδt htT hΛ hM r hr b hb hv hd hang hsource v w hbv hbw n hnv hnw
  have hΛpos := hΛ₀.trans_le hΛ
  let B := Λ⁻¹ * C₁ * (1 + M) ^ 20 *
    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
    dsimp only [B]
    positivity
  have he := hbnd ρ hρ hc D hD hder U ⟨hU.1, hU.2.trans (by norm_num)⟩
    x y hxy hleft hright B hB
    (centralSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
      r b hb hv Λ) (by
        intro s hs u hu
        exact centralSignedLogAnalyticDifference_differentiable Ω hfinite ε (by omega)
          ha hδ hδt (hsub hs).1 (hsub hs).2 hΛpos hε hu.1
            (hu.2.trans hU.2) r hr b hb hv hsource hang) (by
        intro u hu s hs
        have h := h₀ d hdim Ω hfinite hpos t s u Λ M hδt htT
          (hsub hs).1 (hsub hs).2 hu.1 (hu.2.trans hU.2) hΛ hM r hr
            b hb hv hd hang hsource v w hbv hbw n hnv hnw 1 (by norm_num)
        dsimp only at h
        exact ((le_add_of_nonneg_right (mul_nonneg hΛpos.le (norm_nonneg _))).trans h).trans_eq
          (by dsimp only [B]; ring))
    _ (centralSignedLogAnalyticDifference_almostAnalytic_boundary Ω hfinite ε (by omega)
      ha hδ hδt hε r hr hΛpos b hb hv hsource hang isCompact_Icc hsub hρ hχ hU.1 hR N hcut)
  exact he.trans_eq (by dsimp only [B]; ring)

end HighDimensionalNeumannPolya
