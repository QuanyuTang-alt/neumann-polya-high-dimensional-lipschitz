module

public import HighDimensionalNeumannPolya.ShiftedOrdinaryLogUniformEstimate
public import HighDimensionalNeumannPolya.OriginalDensityCountDifference

/-!
The actual ordinary integrated quantum-minus-classical count error.
The original holomorphy, almost-analytic boundary limit and uniform
logarithmic strip bound are all discharged with the frozen data fixed.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def ordinarySignedDensityCountDifference
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (l : ℝ) (r : Point d)
    (j : Fin d) (σ : ℝ) (b : Point d → ℝ) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ s in K, ρ s * ((Module.finrank ℂ (positiveSpectralSubspace
    ((ordinarySignedAnalyticFamily Ω hfinite ε ha ht l r j σ
      (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi)) -
    domainVolume (Ω : Set (Point d)) * ∫ s in K, ρ s * (Real.pi * ∫ ξ,
      scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ)

theorem exists_ordinarySignedDensityCountDifference_bound
    {ρ χ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hχ : ContDiff ℝ ∞ χ)
    {R : ℝ} (hR : 0 < R) (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1)
    (hχtop : χ 1 = 0) (N q : ℕ) (hq : q ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ U ∈ Ioc (0 : ℝ) 1,
      ∀ x y : ℝ, x ≤ y → x ∉ tsupport ρ → y ∉ tsupport ρ →
        ∀ d : ℕ, ∀ Ω : Opens (Point d),
          ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
            ∀ ε : ℝ≥0, ∀ a δ t l σ Λ : ℝ, ∀ ha : 0 < a, ∀ hδ : 0 < δ,
              ∀ hδt : δ ≤ t, 0 ≤ l → l ≤ 2 → 0 < (ε : ℝ) →
                (ε : ℝ) ≤ 1 / 1000 → (ε : ℝ) ≤ δ / 1000 →
                  ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                    ∀ j : Fin d, |σ| = 1 → U ≤ ε * decayWeight j.val →
                      (∀ s ∈ Icc x y, |s| ≤ ε * decayWeight j.val) →
                        0 < Λ → ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                          ∀ hv : ∀ z, |b z| ≤ 1,
                            (∀ z, physicalXSymbol ε ((d : ℝ) / 2) t z ≤ 0 → b z = 0) →
                              (∀ z, b z ≠ 0 → 1 / 25 ≤ σ * z j) →
                                ∀ B : ℝ, 0 ≤ B →
                                  (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
                                    ‖ordinarySignedLogAnalyticDifference Ω hfinite ε ha
                                      (hδ.trans_le hδt) l r j σ b hb hv Λ
                                        ((s : ℂ) + Complex.I * u)‖ ≤ B * u⁻¹ ^ q) →
                                  |ordinarySignedDensityCountDifference Ω hfinite ε ha
                                    (hδ.trans_le hδt) l r j σ b hb hv Λ ρ (Icc x y)| ≤
                                    B * C * (U ^ (N + 1))⁻¹ *
                                      (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_almostAnalytic_density_boundary_bound hρ hc hχ hR hcut hχtop N q hq
  refine ⟨C, hC, ?_⟩
  intro U hU x y hxy hleft hright d Ω hfinite ε a δ t l σ Λ ha hδ hδt hl hl₂
    hεpos hε hεδ r hr j hσ hUε hsub hΛ b hb hv hsource hang B hB hnorm
  apply hbound U hU x y hxy hleft hright B hB
    (ordinarySignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
      l r j σ b hb hv Λ)
  · intro s hs u hu
    simpa only [mul_comm Complex.I] using
      ordinarySignedLogAnalyticDifference_shifted_differentiable Ω hfinite ε ha hδ hδt
        hl hl₂ hΛ hε hεδ r hr j hσ (hsub s hs) hu.1 (hu.2.trans hUε)
          b hb hv hsource hang
  · intro u hu s hs
    simpa only [mul_comm Complex.I] using hnorm u hu s hs
  · exact ordinarySignedLogAnalyticDifference_almostAnalytic_boundary Ω hfinite ε ha hδ
      hδt hl hl₂ hεpos hε hεδ r hr j hσ hΛ b hb hv hsource hang isCompact_Icc
        hsub hρ hχ hU.1 hR N hcut

theorem uniform_ordinarySignedDensityCountDifference_estimate
    (ε : ℝ≥0) {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    {ρ χ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hχ : ContDiff ℝ ∞ χ)
    {R : ℝ} (hR : 0 < R) (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1)
    (hχtop : χ 1 = 0) (N : ℕ) (hN : 21 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
          0 < volume (Ω : Set (Point d)) →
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
                                (∀ z, physicalXSymbol ε ((d : ℝ) / 2) t z ≤ 0 → b z = 0) →
                                  ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                    PhysicalBandSupported w b →
                                      ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                        |ordinarySignedDensityCountDifference Ω hfinite ε ha
                                          (hδ.trans_le hδt) l r j σ b hb hv Λ ρ (Icc x y)| ≤
                                          (Λ⁻¹ * C * (1 + M) ^ 20 *
                                            Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                              relativeHeatMass Ω hfinite) *
                                                (U ^ (N + 1))⁻¹ *
                                                  (U ^ (N - 21 + 1) /
                                                    ((N - 21 : ℕ) + 1 : ℝ)) := by
  obtain ⟨C₁, hC₁, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryShiftedSignedLogAnalyticDifference_estimate ε ha hδ hT hΛ₀ hε hεδ
  obtain ⟨C₂, hC₂, hbnd⟩ :=
    exists_ordinarySignedDensityCountDifference_bound hρ hc hχ hR hcut hχtop N 21 hN
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂.le, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos U hU x y hxy hleft hright
    t l σ Λ M hδt htT hl hl₂ hΛ hM r hr j hσ hUε hsub b hb hv hd hang hsource
      v w hbv hbw n hnv hnw
  have hΛpos := hΛ₀.trans_le hΛ
  let B := Λ⁻¹ * C₁ * (1 + M) ^ 20 *
    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr hΛpos.le) hC₁) (pow_nonneg (by linarith) _))
      (Real.exp_pos _).le) (relativeHeatMass_nonneg Ω hfinite hpos (by omega))
  have he := hbnd U hU x y hxy hleft hright d Ω hfinite ε a δ t l σ Λ ha hδ hδt
    hl hl₂ hεpos hε hεδ r hr j hσ hUε hsub hΛpos b hb hv hsource hang B hB (by
      intro u hu s hs
      have h := h₀ d hdim Ω hfinite hpos t l s u σ Λ M hδt htT hl hl₂ hu.1 hΛ hM
        r hr j hσ (hsub s hs) (hu.2.trans hUε) b hb hv hd hang hsource
          v w hbv hbw n hnv hnw 1 (by norm_num)
      dsimp only at h
      have h' := (le_add_of_nonneg_right (mul_nonneg hΛpos.le (norm_nonneg _))).trans h
      exact h'.trans_eq (by dsimp only [B]; ring))
  exact he.trans_eq (by dsimp only [B]; ring)

end HighDimensionalNeumannPolya
