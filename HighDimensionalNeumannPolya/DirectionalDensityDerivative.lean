module

public import HighDimensionalNeumannPolya.FinitePairStripEstimate
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
Directional derivatives are evaluations of the actual iterated Fréchet
derivative. On affine parameter lines they equal the ordinary iterated
derivatives used in the strip estimate. Compact smooth densities give
integrable directional derivatives for every order.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace HighDimensionalNeumannPolya

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def directionalDensityDerivative (f : E → ℂ) (v : E) (a : ℕ) (x : E) : ℂ :=
  iteratedFDeriv ℝ a f x (fun _ => v)

theorem iteratedDeriv_affine_line_eq_directional
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (v x : E) (a : ℕ) (s : ℝ) :
    iteratedDeriv a (fun t : ℝ => f (x + t • v)) s =
      directionalDensityDerivative f v a (x + s • v) := by
  let g : E → ℂ := fun y => f (x + y)
  let L : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight v
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have hline : (fun t : ℝ => f (x + t • v)) = g ∘ L := by
    funext t
    simp [g, L]
  rw [hline, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hg s (show (a : WithTop ℕ∞) ≤ ∞ from by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [g, L, iteratedFDeriv_comp_add_left, directionalDensityDerivative]

theorem continuous_directionalDensityDerivative
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (v : E) (a : ℕ) :
    Continuous (directionalDensityDerivative f v a) :=
  (continuous_eval_const (fun _ : Fin a => v)).comp
    (hf.continuous_iteratedFDeriv (by simp : (a : WithTop ℕ∞) ≤ ∞))

theorem hasCompactSupport_directionalDensityDerivative
    {f : E → ℂ} (hc : HasCompactSupport f) (v : E) (a : ℕ) :
    HasCompactSupport (directionalDensityDerivative f v a) := by
  change HasCompactSupport
    ((fun A : ContinuousMultilinearMap ℝ (fun _ : Fin a => E) ℂ => A (fun _ => v)) ∘
      iteratedFDeriv ℝ a f)
  exact (hc.iteratedFDeriv a).comp_left (by simp)

theorem integrable_directionalDensityDerivative
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : E) (a : ℕ) :
    Integrable (directionalDensityDerivative f v a) μ :=
  (continuous_directionalDensityDerivative hf v a).integrable_of_hasCompactSupport
    (hasCompactSupport_directionalDensityDerivative hc v a)

end HighDimensionalNeumannPolya
