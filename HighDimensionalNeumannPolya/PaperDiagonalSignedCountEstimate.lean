module

public import HighDimensionalNeumannPolya.PaperDiagonalSignedTwoThresholdCountDifference
public import HighDimensionalNeumannPolya.SourceSupportedDiagonalCountNormalization

/-!
Both whole signed count estimates in the paper's literal normalization.
The quantum and classical equality conventions are independent.
The constants precede both conventions and all angular partitions.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem normalized_count_pair_estimate {A₁ A₂ C₁ C₂ F G : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h₁ : |Real.pi * A₁| ≤ C₁ * F)
    (h₂ : |Real.pi * (A₁ - A₂)| ≤ C₂ * G) :
    |A₁| ≤ ((C₁ + C₂) / Real.pi) * F ∧
      |A₁ - A₂| ≤ ((C₁ + C₂) / Real.pi) * G := by
  constructor
  · calc
      _ ≤ (C₁ * F) / Real.pi := abs_le_div_pi_of_pi_mul_bound h₁
      _ ≤ ((C₁ + C₂) * F) / Real.pi :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hF) Real.pi_pos.le
      _ = _ := by ring
  · calc
      _ ≤ (C₂ * G) / Real.pi := abs_le_div_pi_of_pi_mul_bound h₂
      _ ≤ ((C₁ + C₂) * G) / Real.pi :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hG) Real.pi_pos.le
      _ = _ := by ring

set_option maxHeartbeats 1800000

theorem paper_ordinaryDiagonal_signed_density_count_estimates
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
            ∀ qi ci : Bool, ∀ j : Fin d,
              ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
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
                                                  let A := fun Λ => ordinaryDiagonalSignedDensityCountErrorWithInclusion
                                                    qi ci Ω hfinite ε ha (hδ.trans_le hδt) s V
                                                      l r j σ b hb hvb Λ ρ (Icc x y)
                                                  let F := (1 + (s.card : ℝ)) ^ 2 *
                                                    (1 + (M + M')) ^ 20 *
                                                      Real.exp (-sourceColumnWordRate ε *
                                                        ((j.val + 1 : ℕ) : ℝ) / 2) *
                                                          relativeHeatMass Ω hfinite
                                                  |A Λ₁| ≤ Λ₁⁻¹ * C * F ∧
                                                    |A Λ₁ - A Λ₂| ≤ |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C * F := by
  obtain ⟨C₁, hC₁, d₁, hd₁, hsingle⟩ :=
    paper_ordinaryDiagonal_signed_density_count_difference ε ha hδ hT hΛ₀ hεpos hε hεδ
      hD₀ m hχ hR hcut hχtop
  obtain ⟨C₂, hC₂, d₂, hd₂, hdouble⟩ :=
    paper_ordinaryDiagonal_signed_density_count_twoThreshold_difference ε ha hδ hT hΛ₀
      hεpos hε hεδ hD₀ m hχ hR hcut hχtop
  refine ⟨(C₁ + C₂) / Real.pi, div_pos (add_pos hC₁ hC₂) Real.pi_pos,
    max d₁ d₂, hd₁.trans (le_max_left _ _), ?_⟩
  intro d hdim Ω hfinite hpos qi ci j ρ hρ hc hder x y hxy hleft hright hsub
    t l σ Λ₁ Λ₂ M M' hδt htT hl hl2 h₁ h₂ hM hM' r hr hσ b hb hvb hdb
      hang v w hbv hbw hnv hnw ι s g hg hvg hdg hsum
  dsimp only
  let V := fun n => angularBoundedSymbol (g n) (hg n) (hvg n)
  have hvreal : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((V n).symbol ξ) = (V n).symbol ξ :=
    fun _ _ _ => Complex.conj_ofReal _
  have hsingle' := hsingle d ((le_max_left _ _).trans hdim) Ω hfinite hpos j ρ hρ hc hder
    x y hxy hleft hright hsub t l σ Λ₁ M M' hδt htT hl hl2 h₁ hM hM' r hr hσ
      b hb hvb hdb hang v w hbv hbw hnv hnw ι s g hg hvg hdg hsum
  have hdouble' := hdouble d ((le_max_right _ _).trans hdim) Ω hfinite hpos j ρ hρ hc hder
    x y hxy hleft hright hsub t l σ Λ₁ Λ₂ M M' hδt htT hl hl2 h₁ h₂ hM hM' r hr hσ
      b hb hvb hdb hang v w hbv hbw hnv hnw ι s g hg hvg hdg hsum
  dsimp only at hdouble'
  have hpi (Λ : ℝ) (hΛ : Λ₀ ≤ Λ) :
      ordinaryDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s V l r j σ b hb hvb Λ ρ (Icc x y) =
        Real.pi * ordinaryDiagonalSignedDensityCountErrorWithInclusion qi ci Ω hfinite ε ha
          (hδ.trans_le hδt) s V l r j σ b hb hvb Λ ρ (Icc x y) := by
    rw [ordinaryDiagonalSignedDensityCountErrorWithInclusion_rawAngular_eq qi ci Ω hfinite ε ha hδ
      hδt s V hvreal hl hl2 (hΛ₀.trans_le hΛ) hε hεδ r hr j hσ b hb hvb hang ρ
        measurableSet_Icc hsub]
    exact ordinaryDiagonalSignedDensityCountDifference_eq_pi_mul_error
      Ω hfinite ε ha (hδ.trans_le hδt) s V l r j σ b hb hvb Λ ρ (Icc x y)
  rw [hpi Λ₁ h₁] at hsingle'
  rw [hpi Λ₁ h₁, hpi Λ₂ h₂, ← mul_sub] at hdouble'
  have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
  have hΛpos := hΛ₀.trans_le h₁
  obtain ⟨hA, hB⟩ := normalized_count_pair_estimate hC₁.le hC₂.le
    (F := Λ₁⁻¹ * ((1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
      Real.exp (-sourceColumnWordRate ε * ((j.val + 1 : ℕ) : ℝ) / 2) *
        relativeHeatMass Ω hfinite))
    (G := |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 *
      ((1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
        Real.exp (-sourceColumnWordRate ε * ((j.val + 1 : ℕ) : ℝ) / 2) *
          relativeHeatMass Ω hfinite))
    (by positivity) (by positivity)
    (hsingle'.trans_eq (by ac_rfl)) (hdouble'.trans_eq (by ac_rfl))
  exact ⟨hA.trans_eq (by ac_rfl), hB.trans_eq (by ac_rfl)⟩

theorem paper_centralDiagonal_signed_density_count_estimates
    (ε : ℝ≥0) {a δ T Λ₀ D₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hD₀ : 0 ≤ D₀) (m : ℕ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ} (hR : 0 < R)
    (hcut : ∀ u ∈ Icc (0 : ℝ) R, χ u = 1) (hχtop : χ 1 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
          0 < volume (Ω : Set (Point d)) →
            ∀ qi ci : Bool, ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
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
                                              let A := fun Λ => centralDiagonalSignedDensityCountErrorWithInclusion
                                                qi ci Ω hfinite ε ha (hδ.trans_le hδt) s V
                                                  r b hb hvb Λ ρ (Icc x y)
                                              let F := (1 + (s.card : ℝ)) ^ 2 *
                                                (1 + (M + M')) ^ 20 *
                                                  Real.exp (-sourceColumnWordRate ε *
                                                    ((d + 1 : ℕ) : ℝ) / 2) *
                                                      relativeHeatMass Ω hfinite
                                              |A Λ₁| ≤ Λ₁⁻¹ * C * F ∧
                                                |A Λ₁ - A Λ₂| ≤ |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C * F := by
  obtain ⟨C₁, hC₁, d₁, hd₁, hsingle⟩ :=
    paper_centralDiagonal_signed_density_count_difference ε ha hδ hT hΛ₀ hε
      hD₀ m hχ hR hcut hχtop
  obtain ⟨C₂, hC₂, d₂, hd₂, hdouble⟩ :=
    paper_centralDiagonal_signed_density_count_twoThreshold_difference ε ha hδ hT hΛ₀
      hε hD₀ m hχ hR hcut hχtop
  refine ⟨(C₁ + C₂) / Real.pi, div_pos (add_pos hC₁ hC₂) Real.pi_pos,
    max d₁ d₂, hd₁.trans (le_max_left _ _), ?_⟩
  intro d hdim Ω hfinite hpos qi ci ρ hρ hc hder x y hxy hleft hright hsub
    t Λ₁ Λ₂ M M' hδt htT h₁ h₂ hM hM' r hr b hb hvb hdb hang
      v w hbv hbw hnv hnw ι s g hg hvg hdg hsum
  dsimp only
  let V := fun n => angularBoundedSymbol (g n) (hg n) (hvg n)
  have hvreal : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((V n).symbol ξ) = (V n).symbol ξ :=
    fun _ _ _ => Complex.conj_ofReal _
  have hsingle' := hsingle d ((le_max_left _ _).trans hdim) Ω hfinite hpos ρ hρ hc hder
    x y hxy hleft hright hsub t Λ₁ M M' hδt htT h₁ hM hM' r hr
      b hb hvb hdb hang v w hbv hbw hnv hnw ι s g hg hvg hdg hsum
  have hdouble' := hdouble d ((le_max_right _ _).trans hdim) Ω hfinite hpos ρ hρ hc hder
    x y hxy hleft hright hsub t Λ₁ Λ₂ M M' hδt htT h₁ h₂ hM hM' r hr
      b hb hvb hdb hang v w hbv hbw hnv hnw ι s g hg hvg hdg hsum
  dsimp only at hdouble'
  have hpi (Λ : ℝ) (hΛ : Λ₀ ≤ Λ) :
      centralDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s V r b hb hvb Λ ρ (Icc x y) =
        Real.pi * centralDiagonalSignedDensityCountErrorWithInclusion qi ci Ω hfinite ε ha
          (hδ.trans_le hδt) s V r b hb hvb Λ ρ (Icc x y) := by
    rw [centralDiagonalSignedDensityCountErrorWithInclusion_rawAngular_eq qi ci Ω hfinite ε (by omega)
      ha hδ hδt (hΛ₀.trans_le hΛ) s V hvreal hε r hr b hb hvb hang ρ
        measurableSet_Icc hsub]
    exact centralDiagonalSignedDensityCountDifference_eq_pi_mul_error
      Ω hfinite ε ha (hδ.trans_le hδt) s V r b hb hvb Λ ρ (Icc x y)
  rw [hpi Λ₁ h₁] at hsingle'
  rw [hpi Λ₁ h₁, hpi Λ₂ h₂, ← mul_sub] at hdouble'
  have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
  have hΛpos := hΛ₀.trans_le h₁
  obtain ⟨hA, hB⟩ := normalized_count_pair_estimate hC₁.le hC₂.le
    (F := Λ₁⁻¹ * ((1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
      Real.exp (-sourceColumnWordRate ε * ((d + 1 : ℕ) : ℝ) / 2) *
        relativeHeatMass Ω hfinite))
    (G := |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 *
      ((1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 *
        Real.exp (-sourceColumnWordRate ε * ((d + 1 : ℕ) : ℝ) / 2) *
          relativeHeatMass Ω hfinite))
    (by positivity) (by positivity)
    (hsingle'.trans_eq (by ac_rfl)) (hdouble'.trans_eq (by ac_rfl))
  exact ⟨hA.trans_eq (by ac_rfl), hB.trans_eq (by ac_rfl)⟩

end HighDimensionalNeumannPolya
