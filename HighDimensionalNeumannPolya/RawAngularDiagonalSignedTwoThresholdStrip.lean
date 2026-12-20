module

public import HighDimensionalNeumannPolya.RawAngularDiagonalSignedLambda
public import HighDimensionalNeumannPolya.DiagonalSignedLogUniformEstimate

/-! Two-threshold whole signed logarithmic strip bounds for raw angular weights. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1500000

theorem uniform_ordinaryDiagonalSignedLog_rawAngular_twoThreshold_estimate (ε : ℝ≥0)
    {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l x u σ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
              0 ≤ l → l ≤ 2 → 0 < u → 0 ≤ M → 0 ≤ M' →
                ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                  ∀ j : Fin d, |σ| = 1 → |x| ≤ ε * decayWeight j.val →
                    u ≤ ε * decayWeight j.val →
                      ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                        ∀ hvb : ∀ y, |b y| ≤ 1, (∀ y, ‖fderiv ℝ b y‖ ≤ M) →
                          (∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) →
                            ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                              PhysicalBandSupported w b →
                                ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                  ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                    ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                      ∀ hvg : ∀ m y, |g m y| ≤ 1,
                                        (∀ m y, ‖fderiv ℝ (g m) y‖ ≤ M') →
                                          (∀ y, ∑ m ∈ s, g m y * g m y = 1) →
                                            let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
                                            let f := fun L : ℝ =>
                                              ordinaryDiagonalSignedLogAnalyticDifference Ω
                                                hfinite ε ha (hδ.trans_le hδt) s V
                                                  l r j σ b hb hvb L ((x : ℂ) + Complex.I * u)
                                            ∀ Λ₁ Λ₂ : ℝ, Λ₀ ≤ Λ₁ → Λ₀ ≤ Λ₂ →
                                              ‖f Λ₁ - f Λ₂‖ ≤
                                                |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C *
                                                  (1 + (s.card : ℝ)) ^ 2 *
                                                    (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
                                                      Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                        relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryShiftedDiagonalSignedLogAnalyticDifference_rawAngular_estimate
      ε ha hδ hT hΛ₀ hε hεδ
  refine ⟨C, hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l x u σ M M' hδt htT hl hl2 hu hM hM'
    r hr j hσ hx huε b hb hvb hdb hang v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
  dsimp only
  intro Λ₁ Λ₂ h₁ h₂
  let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
  let f := fun L : ℝ => ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha
    (hδ.trans_le hδt) s V l r j σ b hb hvb L ((x : ℂ) + Complex.I * u)
  let B := C * (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
    dsimp only [B]
    positivity
  have hdif : ∀ L : ℝ, 0 < L → DifferentiableAt ℝ f L := by
    intro L hL
    exact ordinaryDiagonalSignedLogAnalyticDifference_rawAngular_lambda_differentiable (by omega)
      Ω hfinite ε ha hδ hδt htT s V (fun _ _ _ => Complex.conj_ofReal _)
        hl hl2 hε hεδ hM r hr j hσ hx hu huε b hb hvb hdb hang hL
  have hbnd : ∀ L : ℝ, Λ₀ ≤ L → ‖f L‖ + L * ‖deriv f L‖ ≤ L⁻¹ * B := by
    intro L hL
    exact (h₀ d hdim Ω hfinite hpos t l x u σ L M M' hδt htT hl hl2 hu hL hM hM'
      r hr j hσ hx huε b hb hvb hdb hang v w hbv hbw n hnv hnw
        ι s g hg hvg hdg hs).trans_eq (by dsimp only [B]; ac_rfl)
  exact (norm_sub_le_of_positive_parameter_estimate hΛ₀ hB hdif hbnd h₁ h₂).trans_eq
    (by dsimp only [B]; ac_rfl)

theorem uniform_centralDiagonalSignedLog_rawAngular_twoThreshold_estimate (ε : ℝ≥0)
    {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t x u M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
              0 ≤ x → x ≤ 2 → 0 < u → u ≤ 1 / 2 → 0 ≤ M → 0 ≤ M' →
                ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                  ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                    ∀ hvb : ∀ y, |b y| ≤ 1, (∀ y, ‖fderiv ℝ b y‖ ≤ M) →
                      (∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) →
                        ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                          PhysicalBandSupported w b →
                            ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                              ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                  ∀ hvg : ∀ m y, |g m y| ≤ 1,
                                    (∀ m y, ‖fderiv ℝ (g m) y‖ ≤ M') →
                                      (∀ y, ∑ m ∈ s, g m y * g m y = 1) →
                                        let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
                                        let f := fun L : ℝ =>
                                          centralDiagonalSignedLogAnalyticDifference Ω
                                            hfinite ε ha (hδ.trans_le hδt) s V
                                              r b hb hvb L ((x : ℂ) + Complex.I * u)
                                        ∀ Λ₁ Λ₂ : ℝ, Λ₀ ≤ Λ₁ → Λ₀ ≤ Λ₂ →
                                          ‖f Λ₁ - f Λ₂‖ ≤
                                            |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C *
                                              (1 + (s.card : ℝ)) ^ 2 *
                                                (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
                                                  Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                    relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, d₀, hd₀, h₀⟩ :=
    uniform_centralDiagonalSignedLogAnalyticDifference_rawAngular_estimate ε ha hδ hT hΛ₀ hε
  refine ⟨C, hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t x u M M' hδt htT hx hx2 hu hu2 hM hM'
    r hr b hb hvb hdb hang v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
  dsimp only
  intro Λ₁ Λ₂ h₁ h₂
  let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
  let f := fun L : ℝ => centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha
    (hδ.trans_le hδt) s V r b hb hvb L ((x : ℂ) + Complex.I * u)
  let B := C * (1 + (s.card : ℝ)) ^ 2 * (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := by
    have hmass := relativeHeatMass_nonneg Ω hfinite hpos (by omega)
    dsimp only [B]
    positivity
  have hdif : ∀ L : ℝ, 0 < L → DifferentiableAt ℝ f L := by
    intro L hL
    exact centralDiagonalSignedLogAnalyticDifference_rawAngular_lambda_differentiable (by omega)
      Ω hfinite ε ha hδ hδt htT s V (fun _ _ _ => Complex.conj_ofReal _)
        hx hx2 hε hu hu2 hM r hr b hb hvb hdb hang hL
  have hbnd : ∀ L : ℝ, Λ₀ ≤ L → ‖f L‖ + L * ‖deriv f L‖ ≤ L⁻¹ * B := by
    intro L hL
    exact (h₀ d hdim Ω hfinite hpos t x u L M M' hδt htT hx hx2 hu hu2 hL hM hM'
      r hr b hb hvb hdb hang v w hbv hbw n hnv hnw
        ι s g hg hvg hdg hs).trans_eq (by dsimp only [B]; ac_rfl)
  exact (norm_sub_le_of_positive_parameter_estimate hΛ₀ hB hdif hbnd h₁ h₂).trans_eq
    (by dsimp only [B]; ac_rfl)

end HighDimensionalNeumannPolya
