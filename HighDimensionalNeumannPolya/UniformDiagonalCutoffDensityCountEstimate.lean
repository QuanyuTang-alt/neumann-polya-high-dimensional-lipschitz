module

public import HighDimensionalNeumannPolya.DiagonalCutoffAlmostAnalyticBoundary
public import HighDimensionalNeumannPolya.ShiftedOrdinaryDiagonalCutoffLogBound
public import HighDimensionalNeumannPolya.CentralDiagonalCutoffLogBound
public import HighDimensionalNeumannPolya.UniformDensityBoundaryEstimate

/-!
Uniform density estimates for the actual whole diagonal cutoff-minus-base
spectral counts. Constants precede the domain, density, all angular
weights and their derivative budgets. Quadratic cardinality loss and
the combined derivative budget are retained.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1800000

theorem uniform_density_ordinaryDiagonalCutoffCount_estimate
    (ε : ℝ≥0) {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ} (hR : 0 < R)
    (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1) (hχtop : χ 1 = 0)
    (N : ℕ) (hN : 11 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
          0 < volume (Ω : Set (Point d)) →
            ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f : Point d → ℝ,
              ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
                ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
                  ∀ D : ℝ, 0 ≤ D →
                    (∀ k : ℕ, k ≤ N + 1 → densityDerivativeL1 (fun x => (ρ x : ℂ)) k ≤ D) →
                      ∀ U ∈ Ioc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y →
                        x ∉ tsupport ρ → y ∉ tsupport ρ →
                          ∀ t l σ Λ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
                            0 ≤ l → l ≤ 2 → Λ₀ ≤ Λ → 0 ≤ M → 0 ≤ M' →
                              ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                                ∀ j : Fin d, |σ| = 1 → U ≤ ε * decayWeight j.val →
                                  (∀ z ∈ Icc x y, |z| ≤ ε * decayWeight j.val) →
                                    ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                                      ∀ hv : ∀ z, |b z| ≤ 1, (∀ z, ‖fderiv ℝ b z‖ ≤ M) →
                                        (∀ z, b z ≠ 0 → 1 / 25 ≤ σ * z j) →
                                          (∀ z, physicalXSymbol ε ((d : ℝ) / 2) t z ≤ 0 → b z = 0) →
                                            ∀ v : Finset (Fin d), PhysicalBandSupported v b →
                                              ∀ n : ℕ, n ≤ v.card →
                                                ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                                  ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                                    ∀ hvg : ∀ m z, |g m z| ≤ 1,
                                                      (∀ m z, ‖fderiv ℝ (g m) z‖ ≤ M') →
                                                        (∀ z, ∑ m ∈ s, g m z * g m z = 1) →
                                                          let V := fun m => angularBoundedSymbol
                                                            (g m) (hg m) (hvg m)
                                                          |ordinaryDiagonalCutoffDensityCountDifference
                                                            hf hL hfinite ε ha (hδ.trans_le hδt)
                                                            s V l r j σ (angularBoundedSymbol b hb hv)
                                                              Λ ρ (Icc x y)| ≤
                                                            (C * D * (1 + (s.card : ℝ)) ^ 2 *
                                                              cutoffTraceSpatialWeight L *
                                                                (1 + (M + M')) ^ 12 *
                                                                  Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                                    relativeHeatMass Ω hfinite) *
                                                                      (U ^ (N + 1))⁻¹ *
                                                                        (U ^ (N - 11 + 1) /
                                                                          ((N - 11 : ℕ) + 1 : ℝ)) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryShifted_diagonalCutoff_log_bound ε ha hδ hT hΛ₀ hε hεδ
  obtain ⟨C₂, hC₂, hbnd⟩ := exists_uniform_density_boundary_bound hχ hR hcut hχtop N 11 hN
  refine ⟨Q * C₂, mul_nonneg hQ hC₂.le, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos L hL f hf ρ hρ hc D hD hder U hU x y hxy hleft hright
    t l σ Λ M M' hδt htT hl hl₂ hΛ hM hM' r hr j hσ hUε hsub b hb hv hd hang hsource
      v hbv n hnv ι s g hg hvg hdg hsum
  have hΛpos := hΛ₀.trans_le hΛ
  have hbs := angularBoundedSymbol_frozen_source ε t b hb hv hsource
  have hbr := angularBoundedSymbol_real b hb hv
  have hba := angularBoundedSymbol_ordinary_support b hb hv j σ hang
  let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
  have hV : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((V m).symbol ξ) = (V m).symbol ξ :=
    fun m _hm => angularBoundedSymbol_real (g m) (hg m) (hvg m)
  let B := Q * (1 + (s.card : ℝ)) ^ 2 * cutoffTraceSpatialWeight L *
    (1 + (M + M')) ^ 12 * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
      relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    have hmass := relativeHeatMass_nonneg Ω hfinite hpos (hd₀.trans hdim)
    have hspatial := cutoffTraceSpatialWeight_nonneg hL
    dsimp only [B]
    positivity
  have he := hbnd ρ hρ hc D hD hder U hU x y hxy hleft hright B hB
    (ordinaryDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
      s V l r j σ (angularBoundedSymbol b hb hv) Λ) (by
        intro z hz u hu
        exact ordinaryDiagonalCutoffLogAnalyticDifference_shifted_differentiable hf hL hfinite ε
          ha hδ hδt hl hl₂ hΛpos hε hεδ s V hV r hr j hσ (hsub z hz)
          hu.1 (hu.2.trans hUε) _ hbs hbr hba) (by
        intro u hu z hz
        rw [ordinaryDiagonalCutoffLogAnalyticDifference_shifted_eq hf hL hfinite ε ha hδ hδt
          hl hε hεδ s V r hr j hσ (hsub z hz) hu.1.le (hu.2.trans hUε) _ hbs]
        have hh := h₀ d hdim Ω hfinite hpos L hL f hf t l z u σ Λ M M' hδt htT
          hl hl₂ hu.1 hΛ hM hM' r hr j hσ (hsub z hz) (hu.2.trans hUε)
          b hb hv hd hang hsource v hbv n hnv ι s g hg hvg hdg hsum
        exact hh.trans_eq (by dsimp only [B, cutoffTraceParameterWeight]; ac_rfl))
    _ (ordinaryDiagonalCutoffLogAnalyticDifference_almostAnalytic_boundary hf hL hfinite ε
      ha hδ hδt hl hl₂ hεpos hε hεδ s V hV r hr j hσ _ hbs hbr hba hΛpos
      isCompact_Icc hsub hρ hχ hU.1 hR N hcut)
  exact he.trans_eq (by dsimp only [B]; ac_rfl)

theorem uniform_density_centralDiagonalCutoffCount_estimate
    (ε : ℝ≥0) {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀) (hε : (ε : ℝ) ≤ 1 / 1000)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ} (hR : 0 < R)
    (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1) (hχtop : χ 1 = 0)
    (N : ℕ) (hN : 11 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
          0 < volume (Ω : Set (Point d)) →
            ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f : Point d → ℝ,
              ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
                ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
                  ∀ D : ℝ, 0 ≤ D →
                    (∀ k : ℕ, k ≤ N + 1 → densityDerivativeL1 (fun x => (ρ x : ℂ)) k ≤ D) →
                      ∀ U ∈ Ioc (0 : ℝ) (1 / 2), ∀ x y : ℝ, x ≤ y →
                        x ∉ tsupport ρ → y ∉ tsupport ρ → Icc x y ⊆ Icc 0 2 →
                          ∀ t Λ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
                            Λ₀ ≤ Λ → 0 ≤ M → 0 ≤ M' →
                              ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                                ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                                  ∀ hv : ∀ z, |b z| ≤ 1, (∀ z, ‖fderiv ℝ b z‖ ≤ M) →
                                    (∀ z, b z ≠ 0 → ∀ i : Fin d, |z i| ≤ 1 / 5) →
                                      (∀ z, physicalXSymbol ε ((d : ℝ) / 2) t z ≤ 0 → b z = 0) →
                                        ∀ v : Finset (Fin d), PhysicalBandSupported v b →
                                          ∀ n : ℕ, n ≤ v.card →
                                            ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                              ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                                ∀ hvg : ∀ m z, |g m z| ≤ 1,
                                                  (∀ m z, ‖fderiv ℝ (g m) z‖ ≤ M') →
                                                    (∀ z, ∑ m ∈ s, g m z * g m z = 1) →
                                                      let V := fun m => angularBoundedSymbol
                                                        (g m) (hg m) (hvg m)
                                                      |centralDiagonalCutoffDensityCountDifference
                                                        hf hL hfinite ε ha (hδ.trans_le hδt)
                                                        s V r (angularBoundedSymbol b hb hv)
                                                          Λ ρ (Icc x y)| ≤
                                                        (C * D * (1 + (s.card : ℝ)) ^ 2 *
                                                          cutoffTraceSpatialWeight L * (1 + (M + M')) ^ 12 *
                                                            Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                              relativeHeatMass Ω hfinite) *
                                                                (U ^ (N + 1))⁻¹ *
                                                                  (U ^ (N - 11 + 1) /
                                                                    ((N - 11 : ℕ) + 1 : ℝ)) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_central_diagonalCutoff_log_bound ε ha hδ hT hΛ₀ hε
  obtain ⟨C₂, hC₂, hbnd⟩ := exists_uniform_density_boundary_bound hχ hR hcut hχtop N 11 hN
  refine ⟨Q * C₂, mul_nonneg hQ hC₂.le, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos L hL f hf ρ hρ hc D hD hder U hU x y hxy hleft hright hsub
    t Λ M M' hδt htT hΛ hM hM' r hr b hb hv hd hang hsource v hbv n hnv ι s g hg hvg hdg hsum
  have hΛpos := hΛ₀.trans_le hΛ
  have hdpos : 0 < d := by omega
  have hbs := angularBoundedSymbol_frozen_source ε t b hb hv hsource
  have hbr := angularBoundedSymbol_real b hb hv
  have hba := angularBoundedSymbol_central_support b hb hv hang
  let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
  have hV : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((V m).symbol ξ) = (V m).symbol ξ :=
    fun m _hm => angularBoundedSymbol_real (g m) (hg m) (hvg m)
  let B := Q * (1 + (s.card : ℝ)) ^ 2 * cutoffTraceSpatialWeight L *
    (1 + (M + M')) ^ 12 * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
      relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    have hmass := relativeHeatMass_nonneg Ω hfinite hpos (hd₀.trans hdim)
    have hspatial := cutoffTraceSpatialWeight_nonneg hL
    dsimp only [B]
    positivity
  have he := hbnd ρ hρ hc D hD hder U ⟨hU.1, hU.2.trans (by norm_num)⟩
    x y hxy hleft hright B hB
    (centralDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
      s V r (angularBoundedSymbol b hb hv) Λ) (by
        intro z hz u hu
        exact centralDiagonalCutoffLogAnalyticDifference_differentiable hf hL hfinite ε hdpos
          ha hδ hδt (hsub hz).1 (hsub hz).2 hΛpos hε hu.1 (hu.2.trans hU.2)
          s V hV r hr _ hbs hbr hba) (by
        intro u hu z hz
        rw [centralDiagonalCutoffLogAnalyticDifference_eq hf hL hfinite ε ha hδ hδt
          (hsub hz).1 s V r hr _ u hbs]
        have hh := h₀ d hdim Ω hfinite hpos L hL f hf t z u Λ M M' hδt htT
          (hsub hz).1 (hsub hz).2 hu.1 (hu.2.trans hU.2) hΛ hM hM' r hr
          b hb hv hd hang hsource v hbv n hnv ι s g hg hvg hdg hsum
        exact hh.trans_eq (by dsimp only [B, cutoffTraceParameterWeight]; ac_rfl))
    _ (centralDiagonalCutoffLogAnalyticDifference_almostAnalytic_boundary hf hL hfinite ε hdpos
      ha hδ hδt hε s V hV r hr _ hbs hbr hba hΛpos isCompact_Icc hsub hρ hχ hU.1 hR N hcut)
  exact he.trans_eq (by dsimp only [B]; ac_rfl)

end HighDimensionalNeumannPolya
