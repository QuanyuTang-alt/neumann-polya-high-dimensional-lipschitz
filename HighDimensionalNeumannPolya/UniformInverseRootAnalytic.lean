module

public import HighDimensionalNeumannPolya.UniformInverseRoot
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
A globally differentiable bounded-symbol polynomial has an analytic
inverse principal root near any point with a uniform positive real part.
The proof uses a genuine open supremum-norm tube.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace HighDimensionalNeumannPolya

variable {α : Type*} [TopologicalSpace α]

theorem analyticAt_uniformInversePrincipalRoot_comp
    (f : ℂ → α →ᵇ ℂ) {z : ℂ} {δ : ℝ}
    (hf : Differentiable ℂ f) (hδ : 0 < δ)
    (hreal : ∀ x, δ ^ 2 ≤ (f z x).re) :
    AnalyticAt ℂ (fun w => uniformInversePrincipalRoot (f w)) z := by
  let S : Set ℂ := {w | ‖f w - f z‖ < δ ^ 2 / 2}
  have hn : S ∈ 𝓝 z := by
    have hh := hf.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (f z) (by positivity : 0 < δ ^ 2 / 2))
    exact mem_of_superset hh (fun w hw => by
      simpa only [S, mem_ofPred_eq, mem_preimage, Metric.mem_ball, dist_eq_norm] using hw)
  apply DifferentiableOn.analyticAt (s := S) _ hn
  intro w hw
  exact (differentiableAt_uniformInversePrincipalRoot_comp f (hf w)
    (by linarith : 0 < δ / 2) (positiveReal_near_uniform (f z) (f w) hδ hreal hw))
      |>.differentiableWithinAt

end HighDimensionalNeumannPolya
