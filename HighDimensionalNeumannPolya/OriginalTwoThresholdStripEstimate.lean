module

public import HighDimensionalNeumannPolya.OriginalLambdaDifferentiability

/-!
Two-threshold estimates on both original logarithmic strips. The gain
in the difference of thresholds comes from their actual real derivative,
with one constant and dimension threshold for the entire parameter range.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_ordinarySignedLog_twoThreshold_estimate (ε : ℝ≥0)
    {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l s u σ Λ₁ Λ₂ M : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
              0 ≤ l → l ≤ 2 → 0 < u → Λ₀ ≤ Λ₁ → Λ₀ ≤ Λ₂ → 0 ≤ M →
                ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                  ∀ j : Fin d, |σ| = 1 → |s| ≤ ε * decayWeight j.val →
                    u ≤ ε * decayWeight j.val →
                      ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                        ∀ hv : ∀ y, |b y| ≤ 1, (∀ y, ‖fderiv ℝ b y‖ ≤ M) →
                          (∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) →
                            (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                              ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                PhysicalBandSupported w b →
                                  ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                    ‖ordinarySignedLogAnalyticDifference Ω hfinite ε ha
                                      (hδ.trans_le hδt) l r j σ b hb hv Λ₁
                                        ((s : ℂ) + Complex.I * u) -
                                      ordinarySignedLogAnalyticDifference Ω hfinite ε ha
                                        (hδ.trans_le hδt) l r j σ b hb hv Λ₂
                                          ((s : ℂ) + Complex.I * u)‖ ≤
                                      |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
                                        Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                          relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryShiftedSignedLogAnalyticDifference_estimate ε ha hδ hT hΛ₀ hε hεδ
  refine ⟨C, hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l s u σ Λ₁ Λ₂ M hδt htT hl hl₂ hu h₁ h₂ hM
    r hr j hσ hs huε b hb hv hd hang hsource v w hbv hbw n hnv hnw
  let B := C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (pow_nonneg (by linarith) _))
      (pow_nonneg (inv_nonneg.mpr hu.le) _)) (Real.exp_pos _).le)
      (relativeHeatMass_nonneg Ω hfinite hpos (by omega))
  have he := norm_sub_le_of_positive_parameter_estimate hΛ₀ hB
    (fun L hL => ordinarySignedLogAnalyticDifference_lambda_differentiable (by omega)
      Ω hfinite ε ha hδ hδt htT hl hl₂ hε hεδ hM r hr j hσ hs hu huε
        b hb hv hd hang hsource hL)
    (fun L hL => by
      have h := h₀ d hdim Ω hfinite hpos t l s u σ L M hδt htT hl hl₂ hu hL hM
        r hr j hσ hs huε b hb hv hd hang hsource v w hbv hbw n hnv hnw 1 (by norm_num)
      exact h.trans_eq (by dsimp only [B]; ring)) h₁ h₂
  exact he.trans_eq (by dsimp only [B]; ring)

theorem uniform_centralSignedLog_twoThreshold_estimate (ε : ℝ≥0)
    {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t s u Λ₁ Λ₂ M : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
              0 ≤ s → s ≤ 2 → 0 < u → u ≤ 1 / 2 → Λ₀ ≤ Λ₁ → Λ₀ ≤ Λ₂ → 0 ≤ M →
                ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                  ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                    ∀ hv : ∀ y, |b y| ≤ 1, (∀ y, ‖fderiv ℝ b y‖ ≤ M) →
                      (∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) →
                        (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                          ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                            PhysicalBandSupported w b →
                              ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                ‖centralSignedLogAnalyticDifference Ω hfinite ε ha
                                  (hδ.trans_le hδt) r b hb hv Λ₁ ((s : ℂ) + Complex.I * u) -
                                  centralSignedLogAnalyticDifference Ω hfinite ε ha
                                    (hδ.trans_le hδt) r b hb hv Λ₂ ((s : ℂ) + Complex.I * u)‖ ≤
                                  |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
                                    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                      relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, d₀, hd₀, h₀⟩ :=
    uniform_centralSignedLogAnalyticDifference_estimate ε ha hδ hT hΛ₀ hε
  refine ⟨C, hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t s u Λ₁ Λ₂ M hδt htT hs hs₂ hu hu₂ h₁ h₂ hM
    r hr b hb hv hd hang hsource v w hbv hbw n hnv hnw
  let B := C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (pow_nonneg (by linarith) _))
      (pow_nonneg (inv_nonneg.mpr hu.le) _)) (Real.exp_pos _).le)
      (relativeHeatMass_nonneg Ω hfinite hpos (by omega))
  have he := norm_sub_le_of_positive_parameter_estimate hΛ₀ hB
    (fun L hL => centralSignedLogAnalyticDifference_lambda_differentiable (by omega)
      Ω hfinite ε ha hδ hδt htT hs hs₂ hε hu hu₂ hM r hr b hb hv hd hang hsource hL)
    (fun L hL => by
      have h := h₀ d hdim Ω hfinite hpos t s u L M hδt htT hs hs₂ hu hu₂ hL hM
        r hr b hb hv hd hang hsource v w hbv hbw n hnv hnw 1 (by norm_num)
      exact h.trans_eq (by dsimp only [B]; ring)) h₁ h₂
  exact he.trans_eq (by dsimp only [B]; ring)

end HighDimensionalNeumannPolya
