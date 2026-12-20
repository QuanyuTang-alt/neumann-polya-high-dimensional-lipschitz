module

public import HighDimensionalNeumannPolya.OriginalLogDifferenceDensityBoundary

/-!
Holomorphy of the genuine nuclear trace logarithm and uniform logarithmic
growth for a difference of two such traces.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem differentiableAt_nuclearTraceLog {A : ℂ → TraceOperator H H} {w : ℂ}
    (hA : DifferentiableAt ℂ A w) {Λ : ℝ} (hΛ : 0 < Λ)
    (hu : ∀ R : ℝ, 0 < R → IsUnit (1 - (R⁻¹ : ℂ) • (A w).operator)) :
    DifferentiableAt ℂ (fun z => operatorTrace (TraceOperator.spectralLog (A z) Λ).operator)
      w := by
  have hs : ∀ q ∈ Icc (0 : ℝ) 1,
      IsUnit (1 - (q : ℂ) • ((Λ⁻¹ : ℂ) • (A w).operator)) := by
    intro q hq
    simpa only [Complex.ofReal_inv] using
      resolvent_segment_isUnit_of_positive_resolvents _
        (positive_resolvents_real_smul (A w).operator hu (inv_pos.mpr hΛ)) hq.1
  exact (TraceOperator.trace (H := H)).differentiableAt.comp w
    ((TraceOperator.differentiableAt_spectralLog (A w) Λ hs).comp w hA)

theorem upperLogDifference_compact_growth {Q P : ℂ → ℂ} {K : Set ℝ} {C₁ C₀ : ℝ}
    (hC₁ : 0 < C₁) (hC₀ : 0 < C₀)
    (hQ : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      ‖Q ((s : ℂ) + Complex.I * u)‖ ≤ C₁ * (1 + |Real.log u|))
    (hP : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      ‖P ((s : ℂ) + Complex.I * u)‖ ≤ C₀ * (1 + |Real.log u|)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      ‖Q ((s : ℂ) + Complex.I * u) - P ((s : ℂ) + Complex.I * u)‖ ≤
        C * (1 + |Real.log u|) := by
  refine ⟨C₁ + C₀, add_pos hC₁ hC₀, ?_⟩
  filter_upwards [hQ, hP] with u hq hp
  intro s hs
  exact ((norm_sub_le _ _).trans (add_le_add (hq s hs) (hp s hs))).trans_eq
    (by ring)

end HighDimensionalNeumannPolya
