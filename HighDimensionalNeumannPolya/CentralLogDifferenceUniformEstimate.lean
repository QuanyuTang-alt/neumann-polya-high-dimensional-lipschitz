module

public import HighDimensionalNeumannPolya.OriginalSignedLogDifferenceHolomorphy

/-!
The uniform analytic source bound is an estimate on the original central
quantum-minus-classical logarithm itself, including its Lambda derivative.
The source factor is identified exactly, rather than replaced by an
additional comparison hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_centralSignedLogAnalyticDifference_estimate (ε : ℝ≥0)
    {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t s u Λ M : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
              0 ≤ s → s ≤ 2 → 0 < u → u ≤ 1 / 2 → Λ₀ ≤ Λ → 0 ≤ M →
                ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                  ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                    ∀ hv : ∀ y, |b y| ≤ 1, (∀ y, ‖fderiv ℝ b y‖ ≤ M) →
                      (∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) →
                        (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                          ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                            PhysicalBandSupported w b →
                              ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                ∀ τ : ℝ≥0, 0 < τ →
                                  let f := fun L : ℝ =>
                                    centralSignedLogAnalyticDifference Ω hfinite ε ha
                                      (hδ.trans_le hδt) r b hb hv L ((s : ℂ) + Complex.I * u)
                                  ‖f Λ‖ + Λ * ‖deriv f Λ‖ ≤
                                    Λ⁻¹ * C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
                                      Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                        relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, d₀, hd₀, h₀⟩ :=
    uniform_centralSigned_traceLog_analytic_estimate ε ha hδ hT hΛ₀ hε
  refine ⟨C, hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t s u Λ M hδt htT hs hs₂ hu hu₂ hΛ hM r hr
    b hb hv hd hang hsource v w hbv hbw n hnv hnw τ hτ
  have he := h₀ d hdim Ω hfinite hpos t s u Λ M hδt htT hs hs₂ hu hu₂ hΛ hM
    r hr b hb hv hd hang hsource v w hbv hbw n hnv hnw τ hτ
  have hd₂ : 2 ≤ d := by omega
  have huabs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu]
  let J := centralInverseRootSourceFactor hd₂ ε hδ hδt htT hs hs₂
    (hε.trans (by norm_num)) r hr huabs
  let ν := controlledSignedNu ε ha t b hM hb hv hd J
  let A := centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
    r (angularBoundedSymbol b hb hv) ((s : ℂ) + Complex.I * u)
  have heq : (fun L : ℝ => centralSignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) r b hb hv L ((s : ℂ) + Complex.I * u)) =
      spectralTraceLogDifference A ν.symbol.symbol (domainVolume (Ω : Set (Point d))) := by
    funext L
    exact centralSignedLogAnalyticDifference_upper_eq Ω hfinite ε ha
      (hδ.trans_le hδt) s u r b hb hv L
  change ‖spectralTraceLogDifference A ν.symbol.symbol (domainVolume (Ω : Set (Point d))) Λ‖ +
    Λ * ‖deriv (spectralTraceLogDifference A ν.symbol.symbol
      (domainVolume (Ω : Set (Point d)))) Λ‖ ≤ _ at he
  rw [← heq] at he
  exact he

end HighDimensionalNeumannPolya
