module

public import HighDimensionalNeumannPolya.DiagonalSignedAlmostAnalyticBoundary
public import HighDimensionalNeumannPolya.DiagonalSignedLogUniformEstimate
public import HighDimensionalNeumannPolya.UniformDensityBoundaryEstimate

/-!
Both actual whole signed quantum-minus-classical density counts, with
constants preceding domains, densities and finite angular partitions.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_density_ordinaryDiagonalSignedCount_estimate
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
                  densityDerivativeL1 (fun x => (ρ x : ℂ)) k ≤ D) →
                ∀ U ∈ Ioc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y →
                  x ∉ tsupport ρ → y ∉ tsupport ρ →
                    ∀ t l σ Λ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
                      0 ≤ l → l ≤ 2 → Λ₀ ≤ Λ → 0 ≤ M → 0 ≤ M' →
                        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                          ∀ j : Fin d, |σ| = 1 → U ≤ ε * decayWeight j.val →
                            (∀ z ∈ Icc x y, |z| ≤ ε * decayWeight j.val) →
                              ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                                ∀ hvb : ∀ z, |b z| ≤ 1, (∀ z, ‖fderiv ℝ b z‖ ≤ M) →
                                  (∀ z, b z ≠ 0 → 1 / 25 ≤ σ * z j) →
                                    (∀ z, physicalXSymbol ε ((d : ℝ) / 2) t z ≤ 0 →
                                      b z = 0) →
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
                                                            l r j σ b hb hvb Λ ρ (Icc x y)| ≤
                                                          (Λ⁻¹ * C * D * (1 + (s.card : ℝ)) ^ 2 *
                                                            (1 + (M + M')) ^ 20 *
                                                              Real.exp (-sourceColumnWordRate ε *
                                                                (n : ℝ)) * relativeHeatMass Ω hfinite) *
                                                                  (U ^ (N + 1))⁻¹ *
                                                                    (U ^ (N - 21 + 1) /
                                                                      ((N - 21 : ℕ) + 1 : ℝ)) := by
  obtain ⟨C₁, hC₁, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryShiftedDiagonalSignedLogAnalyticDifference_estimate ε ha hδ hT hΛ₀ hε hεδ
  obtain ⟨C₂, hC₂, hbnd⟩ := exists_uniform_density_boundary_bound hχ hR hcut hχtop N 21 hN
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂.le, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos ρ hρ hc D hD hder U hU x y hxy hleft hright
    t l σ Λ M M' hδt htT hl hl2 hΛ hM hM' r hr j hσ hUε hsub b hb hvb hdb
      hang hsource v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
  have hΛpos := hΛ₀.trans_le hΛ
  let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
  have hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((V m).symbol ξ) = (V m).symbol ξ :=
    fun _ _ _ => Complex.conj_ofReal _
  let B := Λ⁻¹ * C₁ * (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
    dsimp only [B]
    positivity
  have he := hbnd ρ hρ hc D hD hder U hU x y hxy hleft hright B hB
    (ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
      s V l r j σ b hb hvb Λ) (by
        intro z hz u hu
        exact ordinaryDiagonalSignedLogAnalyticDifference_shifted_differentiable Ω hfinite ε
          ha hδ hδt s V hvreal hl hl2 hΛpos hε hεδ r hr j hσ (hsub z hz) hu.1
            (hu.2.trans hUε) b hb hvb hsource hang) (by
        intro u hu z hz
        have h := h₀ d hdim Ω hfinite hpos t l z u σ Λ M M' hδt htT hl hl2 hu.1 hΛ
          hM hM' r hr j hσ (hsub z hz) (hu.2.trans hUε) b hb hvb hdb hang hsource
            v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
        dsimp only at h
        exact ((le_add_of_nonneg_right (mul_nonneg hΛpos.le (norm_nonneg _))).trans h).trans_eq
          (by dsimp only [B]; ac_rfl))
    _ (ordinaryDiagonalSignedLogAnalyticDifference_almostAnalytic_boundary Ω hfinite ε
      ha hδ hδt s V hvreal hl hl2 hεpos hε hεδ r hr j hσ hΛpos b hb hvb
        hsource hang isCompact_Icc hsub hρ hχ hU.1 hR N hcut)
  exact he.trans_eq (by dsimp only [B]; ac_rfl)

theorem uniform_density_centralDiagonalSignedCount_estimate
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
                  densityDerivativeL1 (fun x => (ρ x : ℂ)) k ≤ D) →
                ∀ U ∈ Ioc (0 : ℝ) (1 / 2), ∀ x y : ℝ, x ≤ y →
                  x ∉ tsupport ρ → y ∉ tsupport ρ → Icc x y ⊆ Icc 0 2 →
                    ∀ t Λ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T → Λ₀ ≤ Λ → 0 ≤ M → 0 ≤ M' →
                      ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                        ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                          ∀ hvb : ∀ z, |b z| ≤ 1, (∀ z, ‖fderiv ℝ b z‖ ≤ M) →
                            (∀ z, b z ≠ 0 → ∀ i : Fin d, |z i| ≤ 1 / 5) →
                              (∀ z, physicalXSymbol ε ((d : ℝ) / 2) t z ≤ 0 → b z = 0) →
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
                                                    r b hb hvb Λ ρ (Icc x y)| ≤
                                                  (Λ⁻¹ * C * D * (1 + (s.card : ℝ)) ^ 2 *
                                                    (1 + (M + M')) ^ 20 *
                                                      Real.exp (-sourceColumnWordRate ε *
                                                        (n : ℝ)) * relativeHeatMass Ω hfinite) *
                                                          (U ^ (N + 1))⁻¹ *
                                                            (U ^ (N - 21 + 1) /
                                                              ((N - 21 : ℕ) + 1 : ℝ)) := by
  obtain ⟨C₁, hC₁, d₀, hd₀, h₀⟩ :=
    uniform_centralDiagonalSignedLogAnalyticDifference_estimate ε ha hδ hT hΛ₀ hε
  obtain ⟨C₂, hC₂, hbnd⟩ := exists_uniform_density_boundary_bound hχ hR hcut hχtop N 21 hN
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂.le, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos ρ hρ hc D hD hder U hU x y hxy hleft hright hsub
    t Λ M M' hδt htT hΛ hM hM' r hr b hb hvb hdb hang hsource v w hbv hbw
      n hnv hnw ι s g hg hvg hdg hs
  have hΛpos := hΛ₀.trans_le hΛ
  let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
  have hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((V m).symbol ξ) = (V m).symbol ξ :=
    fun _ _ _ => Complex.conj_ofReal _
  let B := Λ⁻¹ * C₁ * (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
    dsimp only [B]
    positivity
  have he := hbnd ρ hρ hc D hD hder U ⟨hU.1, hU.2.trans (by norm_num)⟩
    x y hxy hleft hright B hB
    (centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
      s V r b hb hvb Λ) (by
        intro z hz u hu
        exact centralDiagonalSignedLogAnalyticDifference_differentiable Ω hfinite ε (by omega)
          ha hδ hδt s V hvreal (hsub hz).1 (hsub hz).2 hΛpos hε hu.1
            (hu.2.trans hU.2) r hr b hb hvb hsource hang) (by
        intro u hu z hz
        have h := h₀ d hdim Ω hfinite hpos t z u Λ M M' hδt htT (hsub hz).1 (hsub hz).2
          hu.1 (hu.2.trans hU.2) hΛ hM hM' r hr b hb hvb hdb hang hsource
            v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
        dsimp only at h
        exact ((le_add_of_nonneg_right (mul_nonneg hΛpos.le (norm_nonneg _))).trans h).trans_eq
          (by dsimp only [B]; ac_rfl))
    _ (centralDiagonalSignedLogAnalyticDifference_almostAnalytic_boundary Ω hfinite ε (by omega)
      ha hδ hδt s V hvreal hε r hr hΛpos b hb hvb hsource hang isCompact_Icc
        hsub hρ hχ hU.1 hR N hcut)
  exact he.trans_eq (by dsimp only [B]; ac_rfl)

end HighDimensionalNeumannPolya
