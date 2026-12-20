module

public import HighDimensionalNeumannPolya.PaperDiagonalSignedCountDifference
public import HighDimensionalNeumannPolya.DiagonalCutoffClassicalCountDifference

/-!
Uniform bounds for the actual whole cutoff quantum-minus-classical
counts. The cutoff-minus-base and base-minus-classical errors are
combined with one constant chosen before the cutoff and the partition.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem abs_add_le_combined_count_weight {A B C₁ C₂ w q D F : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hw : 0 ≤ w) (hq : 0 ≤ q)
    (hD : 1 ≤ D) (hF : 0 ≤ F)
    (hA : |A| ≤ C₁ * w * D ^ 12 * F)
    (hB : |B| ≤ q * C₂ * D ^ 20 * F) :
    |A + B| ≤ (C₁ + C₂) * (w + q) * D ^ 20 * F := by
  have hp : D ^ 12 ≤ D ^ 20 := pow_le_pow_right₀ hD (by norm_num)
  have hA' : |A| ≤ C₁ * w * D ^ 20 * F :=
    hA.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (mul_nonneg hC₁ hw)) hF)
  have hc : C₁ * w + q * C₂ ≤ (C₁ + C₂) * (w + q) := by
    nlinarith [mul_nonneg hC₁ hq, mul_nonneg hC₂ hw]
  calc
    _ ≤ |A| + |B| := abs_add_le _ _
    _ ≤ C₁ * w * D ^ 20 * F + q * C₂ * D ^ 20 * F := add_le_add hA' hB
    _ = (C₁ * w + q * C₂) * D ^ 20 * F := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity)) hF

set_option maxHeartbeats 1800000

theorem paper_ordinaryDiagonal_cutoff_classical_density_count_estimate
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
            ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f : Point d → ℝ,
              ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
                ∀ j : Fin d, ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
                  (∀ k : ℕ, k ≤ 24 → densityDerivativeL1 (fun x => (ρ x : ℂ)) k ≤
                    D₀ * (2 + (j.val : ℝ)) ^ m) →
                    ∀ x y : ℝ, x ≤ y → x ∉ tsupport ρ → y ∉ tsupport ρ →
                      (∀ z ∈ Icc x y, |z| ≤ ε * decayWeight j.val) →
                        ∀ t l σ Λ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
                          0 ≤ l → l ≤ 2 → Λ₀ ≤ Λ → 0 ≤ M → 0 ≤ M' →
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
                                                    |ordinaryDiagonalCutoffClassicalDensityCountDifference
                                                      hf hL hfinite ε ha (hδ.trans_le hδt) s
                                                        (fun n => angularBoundedSymbol (g n) (hg n) (hvg n))
                                                          l r j σ b hb hvb Λ ρ (Icc x y)| ≤
                                                      C * (cutoffTraceSpatialWeight L + Λ⁻¹) *
                                                        (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
                                                          Real.exp (-sourceColumnWordRate ε *
                                                            ((j.val + 1 : ℕ) : ℝ) / 2) *
                                                              relativeHeatMass Ω hfinite := by
  obtain ⟨C₁, hC₁, d₁, hd₁, hcutoff⟩ :=
    paper_ordinaryDiagonal_cutoff_density_count_difference ε ha hδ hT hΛ₀ hεpos hε hεδ
      hD₀ m hχ hR hcut hχtop
  obtain ⟨C₂, hC₂, d₂, hd₂, hsigned⟩ :=
    paper_ordinaryDiagonal_signed_density_count_difference ε ha hδ hT hΛ₀ hεpos hε hεδ
      hD₀ m hχ hR hcut hχtop
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max d₁ d₂, hd₁.trans (le_max_left _ _), ?_⟩
  intro d hdim Ω hfinite hpos L hL f hf j ρ hρ hc hder x y hxy hleft hright hsub
    t l σ Λ M M' hδt htT hl hl2 hΛ hM hM' r hr hσ b hb hvb hdb hang
      v w hbv hbw hnv hnw ι s g hg hvg hdg hsum
  have hA := hcutoff d ((le_max_left _ _).trans hdim) Ω hfinite hpos L hL f hf
    j ρ hρ hc hder x y hxy hleft hright hsub t l σ Λ M M' hδt htT hl hl2 hΛ
      hM hM' r hr hσ b hb hvb hdb hang v hbv hnv ι s g hg hvg hdg hsum
  have hB := hsigned d ((le_max_right _ _).trans hdim) Ω hfinite hpos
    j ρ hρ hc hder x y hxy hleft hright hsub t l σ Λ M M' hδt htT hl hl2 hΛ
      hM hM' r hr hσ b hb hvb hdb hang v w hbv hbw hnv hnw ι s g hg hvg hdg hsum
  rw [ordinaryDiagonalCutoffClassicalDensityCountDifference_eq_sum]
  have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
  have hweight := cutoffTraceSpatialWeight_nonneg hL
  have hΛpos := hΛ₀.trans_le hΛ
  have he := abs_add_le_combined_count_weight hC₁.le hC₂.le hweight
    (inv_nonneg.mpr hΛpos.le) (by linarith : 1 ≤ 1 + (M + M'))
    (F := (1 + (s.card : ℝ)) ^ 2 *
      Real.exp (-sourceColumnWordRate ε * ((j.val + 1 : ℕ) : ℝ) / 2) *
        relativeHeatMass Ω hfinite) (by positivity)
    (hA.trans_eq (by ac_rfl)) (hB.trans_eq (by ac_rfl))
  exact he.trans_eq (by ac_rfl)

theorem paper_centralDiagonal_cutoff_classical_density_count_estimate
    (ε : ℝ≥0) {a δ T Λ₀ D₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hD₀ : 0 ≤ D₀) (m : ℕ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ} (hR : 0 < R)
    (hcut : ∀ u ∈ Icc (0 : ℝ) R, χ u = 1) (hχtop : χ 1 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
          0 < volume (Ω : Set (Point d)) →
            ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f : Point d → ℝ,
              ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
                ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
                  (∀ k : ℕ, k ≤ 24 → densityDerivativeL1 (fun x => (ρ x : ℂ)) k ≤
                    D₀ * (2 + (d : ℝ)) ^ m) →
                    ∀ x y : ℝ, x ≤ y → x ∉ tsupport ρ → y ∉ tsupport ρ → Icc x y ⊆ Icc 0 2 →
                      ∀ t Λ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
                        Λ₀ ≤ Λ → 0 ≤ M → 0 ≤ M' →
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
                                                  |centralDiagonalCutoffClassicalDensityCountDifference
                                                    hf hL hfinite ε ha (hδ.trans_le hδt) s
                                                      (fun n => angularBoundedSymbol (g n) (hg n) (hvg n))
                                                        r b hb hvb Λ ρ (Icc x y)| ≤
                                                    C * (cutoffTraceSpatialWeight L + Λ⁻¹) *
                                                      (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
                                                        Real.exp (-sourceColumnWordRate ε *
                                                          ((d + 1 : ℕ) : ℝ) / 2) *
                                                            relativeHeatMass Ω hfinite := by
  obtain ⟨C₁, hC₁, d₁, hd₁, hcutoff⟩ :=
    paper_centralDiagonal_cutoff_density_count_difference ε ha hδ hT hΛ₀ hε
      hD₀ m hχ hR hcut hχtop
  obtain ⟨C₂, hC₂, d₂, hd₂, hsigned⟩ :=
    paper_centralDiagonal_signed_density_count_difference ε ha hδ hT hΛ₀ hε
      hD₀ m hχ hR hcut hχtop
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max d₁ d₂, hd₁.trans (le_max_left _ _), ?_⟩
  intro d hdim Ω hfinite hpos L hL f hf ρ hρ hc hder x y hxy hleft hright hsub
    t Λ M M' hδt htT hΛ hM hM' r hr b hb hvb hdb hang
      v w hbv hbw hnv hnw ι s g hg hvg hdg hsum
  have hA := hcutoff d ((le_max_left _ _).trans hdim) Ω hfinite hpos L hL f hf
    ρ hρ hc hder x y hxy hleft hright hsub t Λ M M' hδt htT hΛ hM hM'
      r hr b hb hvb hdb hang v hbv hnv ι s g hg hvg hdg hsum
  have hB := hsigned d ((le_max_right _ _).trans hdim) Ω hfinite hpos
    ρ hρ hc hder x y hxy hleft hright hsub t Λ M M' hδt htT hΛ hM hM'
      r hr b hb hvb hdb hang v w hbv hbw hnv hnw ι s g hg hvg hdg hsum
  rw [centralDiagonalCutoffClassicalDensityCountDifference_eq_sum]
  have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
  have hweight := cutoffTraceSpatialWeight_nonneg hL
  have hΛpos := hΛ₀.trans_le hΛ
  have he := abs_add_le_combined_count_weight hC₁.le hC₂.le hweight
    (inv_nonneg.mpr hΛpos.le) (by linarith : 1 ≤ 1 + (M + M'))
    (F := (1 + (s.card : ℝ)) ^ 2 *
      Real.exp (-sourceColumnWordRate ε * ((d + 1 : ℕ) : ℝ) / 2) *
        relativeHeatMass Ω hfinite) (by positivity)
    (hA.trans_eq (by ac_rfl)) (hB.trans_eq (by ac_rfl))
  exact he.trans_eq (by ac_rfl)

end HighDimensionalNeumannPolya
