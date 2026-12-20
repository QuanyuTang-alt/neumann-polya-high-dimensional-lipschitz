module

public import HighDimensionalNeumannPolya.CentralLogDifferenceUniformEstimate
public import HighDimensionalNeumannPolya.OriginalDensityCountDifference

/-!
An actual dimension-uniform integrated count error for the original
central continuation. Every logarithmic strip estimate, holomorphy and
boundary-limit premise is discharged. Constants precede dimensions,
domains, strip heights and angular sources.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_centralSignedDensityCountDifference_estimate
    (ε : ℝ≥0) {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀) (hε : (ε : ℝ) ≤ 1 / 1000)
    {ρ χ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hχ : ContDiff ℝ ∞ χ)
    {R : ℝ} (hR : 0 < R) (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1)
    (hχtop : χ 1 = 0) (N : ℕ) (hN : 21 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
          0 < volume (Ω : Set (Point d)) →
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
                                    (Λ⁻¹ * C * (1 + M) ^ 20 *
                                      Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                        relativeHeatMass Ω hfinite) *
                                          (U ^ (N + 1))⁻¹ *
                                            (U ^ (N - 21 + 1) / ((N - 21 : ℕ) + 1 : ℝ)) := by
  obtain ⟨C₁, hC₁, d₀, hd₀, h₀⟩ :=
    uniform_centralSignedLogAnalyticDifference_estimate ε ha hδ hT hΛ₀ hε
  obtain ⟨C₂, hC₂, hbnd⟩ :=
    exists_centralSignedDensityCountDifference_bound hρ hc hχ hR hcut hχtop N 21 hN
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂.le, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos U hU x y hxy hleft hright hsub
    t Λ M hδt htT hΛ hM r hr b hb hv hd hang hsource v w hbv hbw n hnv hnw
  have hdimpos : 0 < d := by omega
  have hΛpos := hΛ₀.trans_le hΛ
  let B := Λ⁻¹ * C₁ * (1 + M) ^ 20 *
    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr hΛpos.le) hC₁) (pow_nonneg (by linarith) _))
      (Real.exp_pos _).le) (relativeHeatMass_nonneg Ω hfinite hpos (by omega))
  have he := hbnd U hU x y hxy hleft hright hsub d Ω hfinite ε hdimpos a δ t Λ
    ha hδ hδt hε r hr hΛpos b hb hv hsource hang B hB (by
      intro u hu s hs
      have h := h₀ d hdim Ω hfinite hpos t s u Λ M hδt htT
        (hsub hs).1 (hsub hs).2 hu.1 (hu.2.trans hU.2) hΛ hM r hr
          b hb hv hd hang hsource v w hbv hbw n hnv hnw 1 (by norm_num)
      dsimp only at h
      have h' := (le_add_of_nonneg_right (mul_nonneg hΛpos.le (norm_nonneg _))).trans h
      exact h'.trans_eq (by dsimp only [B]; ring))
  exact he.trans_eq (by dsimp only [B]; ring)

end HighDimensionalNeumannPolya
