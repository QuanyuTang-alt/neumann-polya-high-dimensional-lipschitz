module

public import HighDimensionalNeumannPolya.WeightedEdgeError

/-!
The genuine scalar weighted commutator integral for each of the five
regularization differences is uniformly little-o of the heat loss.
The scale below depends only on the profile, weight and tolerance.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

theorem exists_small_edgeLogScale (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ K * (q * Real.log (2 / q)) < ε := by
  have ht : Tendsto (fun q : ℝ => K * (q * Real.log (2 / q)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_edgeLogScale_zero.const_mul K
  have he : ∀ᶠ q : ℝ in 𝓝[>] 0, K * (q * Real.log (2 / q)) < ε :=
    ht.eventually (eventually_lt_nhds hε)
  have hq₁ : ∀ᶠ q : ℝ in 𝓝[>] 0, q < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hall : ∀ᶠ q : ℝ in 𝓝[>] 0,
      0 < q ∧ q ≤ 1 ∧ K * (q * Real.log (2 / q)) < ε := by
    filter_upwards [self_mem_nhdsWithin, hq₁, he] with q hq hq1 hqe
    exact ⟨hq, hq1.le, hqe⟩
  exact hall.exists

theorem integral_profileDifference_uniform_relative_convergence (N : ℕ) (b : EdgeKind) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ), 0 < a → a < δ →
          (∫ v, weightedEdgeIntegral
            (fun x => regularizedEdgeProfile a b x - sharpEdgeProfile b x) N t v
              ∂indicatorSpectrum Ω hfinite) ≤
            ε * normalizedHeatLoss Ω hfinite (1 / 4) := by
  intro ε hε
  let K := edgeWeightConstant
    (edgeProfileConstant FrozenTrial.edgeDerivativeConstant b + edgeProfileConstant 1 b) N *
    (7920 * polynomialExpConstant (2 * N + 2 * edgeProfileDegree b) * Real.exp 1)
  obtain ⟨q, hq, hq1, hqε⟩ := exists_small_edgeLogScale K (by linarith : 0 < ε / 2)
  let T := 2048 * (2 : ℝ) ^ (2 * N) * polynomialExpConstant (2 * N) * Real.exp 1 /
    tailHeatDeficit q
  have hT : 0 < T := by
    dsimp only [T]
    have hp := polynomialExpConstant_pos (2 * N)
    have hd := tailHeatDeficit_pos hq
    positivity
  refine ⟨min 1 (ε / (2 * T)), lt_min (by norm_num) (by positivity), ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have ha1 : a ≤ 1 := (lt_min_iff.mp haδ).1.le
  have haT : T * a < ε / 2 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * T)).mp (lt_min_iff.mp haδ).2
    linarith only [h]
  have hb := integral_profileDifference_relative_error_le Ω hfinite hpos hd
    ht ht1 hq hq1 ha ha1 N b
  change (∫ v, weightedEdgeIntegral
    (fun x => regularizedEdgeProfile a b x - sharpEdgeProfile b x) N t v
      ∂indicatorSpectrum Ω hfinite) ≤
    (K * (q * Real.log (2 / q)) + T * a) * normalizedHeatLoss Ω hfinite (1 / 4) at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hqε, haT]) (normalizedHeatLoss_nonneg Ω hfinite (1 / 4)))

end HighDimensionalNeumannPolya
