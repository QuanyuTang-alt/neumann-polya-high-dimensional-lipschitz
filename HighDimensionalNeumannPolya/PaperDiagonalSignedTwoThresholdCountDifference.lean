module

public import HighDimensionalNeumannPolya.UniformRawAngularDiagonalSignedTwoThresholdCountEstimate
public import HighDimensionalNeumannPolya.PaperDiagonalSignedCountDifference

/-!
Order-23 estimates for changes of the actual whole signed counts.
Polynomial density and height losses are absorbed while retaining
the exact threshold difference and the lower-threshold factor.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1800000

theorem paper_ordinaryDiagonal_signed_density_count_twoThreshold_difference
    (ε : ℝ≥0) {a δ T Λ₀ D₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (hD₀ : 0 ≤ D₀) (m : ℕ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ} (hR : 0 < R)
    (hcut : ∀ u ∈ Icc (0 : ℝ) R, χ u = 1) (hχtop : χ 1 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
          0 < volume (Ω : Set (Point d)) →
            ∀ j : Fin d, ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
              (∀ k : ℕ, k ≤ 24 → densityDerivativeL1 (fun x => (ρ x : ℂ)) k ≤
                D₀ * (2 + (j.val : ℝ)) ^ m) →
                ∀ x y : ℝ, x ≤ y → x ∉ tsupport ρ → y ∉ tsupport ρ →
                  (∀ z ∈ Icc x y, |z| ≤ ε * decayWeight j.val) →
                    ∀ t l σ Λ₁ Λ₂ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
                      0 ≤ l → l ≤ 2 → Λ₀ ≤ Λ₁ → Λ₀ ≤ Λ₂ → 0 ≤ M → 0 ≤ M' →
                        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                          |σ| = 1 → ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                            ∀ hvb : ∀ z, |b z| ≤ 1, (∀ z, ‖fderiv ℝ b z‖ ≤ M) →
                              (∀ z, b z ≠ 0 → 1 / 25 ≤ σ * z j) →
                                  ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                    PhysicalBandSupported w b → j.val ≤ v.card → j.val ≤ w.card →
                                      ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                        ∀ hg : ∀ n, ContDiff ℝ 1 (g n),
                                          ∀ hvg : ∀ n z, |g n z| ≤ 1,
                                            (∀ n z, ‖fderiv ℝ (g n) z‖ ≤ M') →
                                              (∀ z, ∑ n ∈ s, g n z * g n z = 1) →
                                                let V := fun n =>
                                                  angularBoundedSymbol (g n) (hg n) (hvg n)
                                                |ordinaryDiagonalSignedDensityCountDifference Ω hfinite
                                                  ε ha (hδ.trans_le hδt) s V l r j σ b hb hvb
                                                    Λ₁ ρ (Icc x y) -
                                                  ordinaryDiagonalSignedDensityCountDifference Ω hfinite
                                                    ε ha (hδ.trans_le hδt) s V l r j σ b hb hvb
                                                      Λ₂ ρ (Icc x y)| ≤
                                                  |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C *
                                                    (1 + (s.card : ℝ)) ^ 2 *
                                                      (1 + (M + M')) ^ 20 *
                                                        Real.exp (-sourceColumnWordRate ε *
                                                          ((j.val + 1 : ℕ) : ℝ) / 2) *
                                                            relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ :=
    uniform_density_ordinaryDiagonalSignedCount_rawAngular_twoThreshold_estimate ε ha hδ hT hΛ₀
      hεpos hε hεδ hχ hR hcut hχtop 23 (by norm_num)
  obtain ⟨K, hK, habs⟩ := exists_density_indexed_height_absorption hεpos
    (sourceColumnWordRate_pos ε) (mul_nonneg hD₀ (by positivity : (0 : ℝ) ≤ 2 ^ m)) m 21
  refine ⟨Q * K * Real.exp (sourceColumnWordRate ε / 2) + 1, by positivity, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos j ρ hρ hc hder x y hxy hleft hright hsub
    t l σ Λ₁ Λ₂ M M' hδt htT hl hl2 h₁ h₂ hM hM' r hr hσ b hb hvb hdb hang
      v w hbv hbw hnv hnw ι s g hg hvg hdg hsum
  dsimp only
  let U : ℝ := ε * decayWeight j.val
  let D : ℝ := (D₀ * 2 ^ m) * (1 + (j.val : ℝ)) ^ m
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hbudget : ∀ k : ℕ, k ≤ 23 + 1 → densityDerivativeL1 (fun x => (ρ x : ℂ)) k ≤ D :=
    fun k hk => (hder k hk).trans (successor_density_budget_le hD₀ m j.val)
  have hU : U ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hεpos (decayWeight_pos j.val),
    (mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg).trans
      (by simpa only [mul_one] using hε.trans (by norm_num : (1 : ℝ) / 1000 ≤ 1))⟩
  have he := h₀ d hdim Ω hfinite hpos ρ hρ hc D hD hbudget U hU
    x y hxy hleft hright t l σ Λ₁ Λ₂ M M' hδt htT hl hl2 h₁ h₂ hM hM' r hr j hσ
      le_rfl hsub b hb hvb hdb hang v w hbv hbw j.val hnv hnw
        ι s g hg hvg hdg hsum
  have hh := habs j.val 23 (by norm_num) D hD le_rfl
  have hmass := relativeHeatMass_nonneg Ω hfinite hpos (hd₀.trans hdim)
  have he' : |ordinaryDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
      s (fun n => angularBoundedSymbol (g n) (hg n) (hvg n)) l r j σ b hb hvb Λ₁ ρ (Icc x y) -
      ordinaryDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s (fun n => angularBoundedSymbol (g n) (hg n) (hvg n)) l r j σ b hb hvb Λ₂ ρ (Icc x y)| ≤
      (|Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
        relativeHeatMass Ω hfinite) * Q * D * Real.exp (-sourceColumnWordRate ε * (j.val : ℝ)) *
          almostAnalyticAreaHeightFactor 23 21 U :=
    he.trans_eq (by unfold almostAnalyticAreaHeightFactor; ac_rfl)
  have hout := abs_le_of_density_height_estimate (by positivity) hQ le_rfl hK
    (Real.exp_pos _).le he' hh
  exact (successor_exponential_bound (by positivity) hout).trans_eq (by ac_rfl)

theorem paper_centralDiagonal_signed_density_count_twoThreshold_difference
    (ε : ℝ≥0) {a δ T Λ₀ D₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hD₀ : 0 ≤ D₀) (m : ℕ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ} (hR : 0 < R)
    (hcut : ∀ u ∈ Icc (0 : ℝ) R, χ u = 1) (hχtop : χ 1 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
          0 < volume (Ω : Set (Point d)) →
            ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
              (∀ k : ℕ, k ≤ 24 → densityDerivativeL1 (fun x => (ρ x : ℂ)) k ≤
                D₀ * (2 + (d : ℝ)) ^ m) →
                ∀ x y : ℝ, x ≤ y → x ∉ tsupport ρ → y ∉ tsupport ρ → Icc x y ⊆ Icc 0 2 →
                  ∀ t Λ₁ Λ₂ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
                    Λ₀ ≤ Λ₁ → Λ₀ ≤ Λ₂ → 0 ≤ M → 0 ≤ M' →
                      ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                        ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                          ∀ hvb : ∀ z, |b z| ≤ 1, (∀ z, ‖fderiv ℝ b z‖ ≤ M) →
                            (∀ z, b z ≠ 0 → ∀ i : Fin d, |z i| ≤ 1 / 5) →
                                ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                  PhysicalBandSupported w b → d ≤ v.card → d ≤ w.card →
                                    ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                      ∀ hg : ∀ n, ContDiff ℝ 1 (g n),
                                        ∀ hvg : ∀ n z, |g n z| ≤ 1,
                                          (∀ n z, ‖fderiv ℝ (g n) z‖ ≤ M') →
                                            (∀ z, ∑ n ∈ s, g n z * g n z = 1) →
                                              let V := fun n =>
                                                angularBoundedSymbol (g n) (hg n) (hvg n)
                                              |centralDiagonalSignedDensityCountDifference Ω hfinite
                                                ε ha (hδ.trans_le hδt) s V r b hb hvb Λ₁ ρ (Icc x y) -
                                                centralDiagonalSignedDensityCountDifference Ω hfinite
                                                  ε ha (hδ.trans_le hδt) s V r b hb hvb Λ₂ ρ (Icc x y)| ≤
                                                |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C *
                                                  (1 + (s.card : ℝ)) ^ 2 *
                                                    (1 + (M + M')) ^ 20 *
                                                      Real.exp (-sourceColumnWordRate ε *
                                                        ((d + 1 : ℕ) : ℝ) / 2) *
                                                          relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ :=
    uniform_density_centralDiagonalSignedCount_rawAngular_twoThreshold_estimate ε ha hδ hT hΛ₀
      hε hχ hR hcut hχtop 23 (by norm_num)
  obtain ⟨K, hK, habs⟩ := exists_density_fixed_height_absorption
    (by norm_num : (0 : ℝ) < 1 / 2) (sourceColumnWordRate_pos ε)
      (mul_nonneg hD₀ (by positivity : (0 : ℝ) ≤ 2 ^ m)) m 21
  refine ⟨Q * K * Real.exp (sourceColumnWordRate ε / 2) + 1, by positivity, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos ρ hρ hc hder x y hxy hleft hright hsub
    t Λ₁ Λ₂ M M' hδt htT h₁ h₂ hM hM' r hr b hb hvb hdb hang v w hbv hbw
      hnv hnw ι s g hg hvg hdg hsum
  dsimp only
  let D : ℝ := (D₀ * 2 ^ m) * (1 + (d : ℝ)) ^ m
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hbudget : ∀ k : ℕ, k ≤ 23 + 1 → densityDerivativeL1 (fun x => (ρ x : ℂ)) k ≤ D :=
    fun k hk => (hder k hk).trans (successor_density_budget_le hD₀ m d)
  have he := h₀ d hdim Ω hfinite hpos ρ hρ hc D hD hbudget (1 / 2)
    (by norm_num) x y hxy hleft hright hsub t Λ₁ Λ₂ M M' hδt htT h₁ h₂ hM hM'
      r hr b hb hvb hdb hang v w hbv hbw d hnv hnw ι s g hg hvg hdg hsum
  have hh := habs d 23 (by norm_num) D hD le_rfl
  have hmass := relativeHeatMass_nonneg Ω hfinite hpos (hd₀.trans hdim)
  have he' : |centralDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
      s (fun n => angularBoundedSymbol (g n) (hg n) (hvg n)) r b hb hvb Λ₁ ρ (Icc x y) -
      centralDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s (fun n => angularBoundedSymbol (g n) (hg n) (hvg n)) r b hb hvb Λ₂ ρ (Icc x y)| ≤
      (|Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
        relativeHeatMass Ω hfinite) * Q * D * Real.exp (-sourceColumnWordRate ε * (d : ℝ)) *
          almostAnalyticAreaHeightFactor 23 21 (1 / 2) :=
    he.trans_eq (by unfold almostAnalyticAreaHeightFactor; ac_rfl)
  have hout := abs_le_of_density_height_estimate (by positivity) hQ le_rfl hK
    (Real.exp_pos _).le he' hh
  exact (successor_exponential_bound (by positivity) hout).trans_eq (by ac_rfl)

end HighDimensionalNeumannPolya
