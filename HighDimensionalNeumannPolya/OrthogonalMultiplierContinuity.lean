module

public import HighDimensionalNeumannPolya.OrthogonalSymbolMeasurability
public import Mathlib.Topology.ContinuousMap.Compact

/-!
Actual compactly supported momentum multipliers vary continuously in
operator norm under orthogonal frame rotation. The proof compares the
literal multiplier difference with the supremum norm on a fixed ball.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem BoundedSymbol.norm_operator_sub_le (m n : BoundedSymbol (Point d)) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ ξ, ‖m.symbol ξ - n.symbol ξ‖ ≤ C) :
    ‖m.operator volume - n.operator volume‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [m.operator_coeFn volume f, n.operator_coeFn volume f,
    Lp.coeFn_sub (m.operator volume f) (n.operator volume f)] with ξ hm hn hs
  change ‖(m.operator volume f - n.operator volume f) ξ‖ ≤ C * ‖f ξ‖
  rw [hs, Pi.sub_apply, hm, hn, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (h ξ) (norm_nonneg _)

theorem continuous_orthogonalMultiplier (m : BoundedSymbol (Point d))
    (hm : Continuous m.symbol) (R : ℝ)
    (hs : ∀ ξ, ξ ∉ Metric.closedBall (0 : Point d) R → m.symbol ξ = 0) :
    Continuous (fun U : OrthogonalFrame d =>
      (m.orthogonalPullback (frameIsometry U)).operator volume) := by
  let K := Metric.closedBall (0 : Point d) R
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Point d) R)
  let F (U : OrthogonalFrame d) : C(K, ℂ) :=
    ⟨fun ξ => m.symbol (frameIsometry U ξ),
      hm.comp ((frameIsometry U).continuous.comp continuous_subtype_val)⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_orthogonalFrameSymbol m hm).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hbound (U V : OrthogonalFrame d) :
      ‖(m.orthogonalPullback (frameIsometry U)).operator volume -
        (m.orthogonalPullback (frameIsometry V)).operator volume‖ ≤ ‖F U - F V‖ := by
    apply BoundedSymbol.norm_operator_sub_le _ _ (norm_nonneg _)
    intro ξ
    by_cases hξ : ξ ∈ K
    · exact (F U - F V).norm_coe_le_norm ⟨ξ, hξ⟩
    · have hU : frameIsometry U ξ ∉ Metric.closedBall (0 : Point d) R := by
        simpa only [K, Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hξ
      have hV : frameIsometry V ξ ∉ Metric.closedBall (0 : Point d) R := by
        simpa only [K, Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hξ
      change ‖m.symbol (frameIsometry U ξ) - m.symbol (frameIsometry V ξ)‖ ≤ _
      rw [hs _ hU, hs _ hV, sub_self, norm_zero]
      exact norm_nonneg _
  rw [continuous_iff_continuousAt]
  intro U
  rw [Metric.continuousAt_iff']
  intro η hη
  have h : ∀ᶠ V in 𝓝 U, dist (F V) (F U) < η :=
    (Metric.continuousAt_iff'.mp hF.continuousAt) η hη
  filter_upwards [h] with V hV
  simp only [dist_eq_norm] at hV ⊢
  exact (hbound V U).trans_lt hV

end HighDimensionalNeumannPolya
