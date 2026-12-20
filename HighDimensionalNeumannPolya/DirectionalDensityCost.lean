module

public import HighDimensionalNeumannPolya.DirectionalDensityDerivative
public import HighDimensionalNeumannPolya.FiniteSignedDirectionalCharts

/-!
Fubini identifies the integrated affine-line cost with the original
directional derivative L1 cost, retaining each height and derivative.
The derivatives are genuine iterated Fréchet derivatives of the density.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace HighDimensionalNeumannPolya

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  (ν : Measure Z) [SFinite ν]
  [IsFiniteMeasureOnCompacts (ν.prod (volume : Measure ℝ))]

def directionalDensityDerivativeL1 (f : Z × ℝ → ℂ) (v : Z × ℝ) (a : ℕ) : ℝ :=
  ∫ p, ‖directionalDensityDerivative f v a p‖ ∂ν.prod volume

def directionalDensityCost (f : Z × ℝ → ℂ) (κ h : ℝ) (q : ℕ) : ℝ :=
  (κ * h)⁻¹ ^ q * ∑ a ∈ Finset.range 4,
    h ^ a * directionalDensityDerivativeL1 ν f (0, 1) a

omit [SecondCountableTopology Z] [SFinite ν] in
theorem integrable_affine_line_densityDerivativeL1
    {f : Z × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (a : ℕ) :
    Integrable (fun t : Z => densityDerivativeL1 (fun s : ℝ => f (t, s)) a) ν := by
  have hi := (integrable_directionalDensityDerivative (μ := ν.prod volume)
    hf hc (0, 1) a).norm.integral_prod_left
  have he : (fun t : Z => ∫ s : ℝ, ‖directionalDensityDerivative f (0, 1) a (t, s)‖) =
      fun t => densityDerivativeL1 (fun s : ℝ => f (t, s)) a := by
    funext t
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by
      have hline := iteratedDeriv_affine_line_eq_directional hf (0, 1) (t, 0) a s
      simpa only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk,
        add_zero, zero_add] using congrArg norm hline.symm
  simpa only [he] using hi

omit [SecondCountableTopology Z] in
theorem integral_affine_line_densityDerivativeL1
    {f : Z × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (a : ℕ) :
    (∫ t : Z, densityDerivativeL1 (fun s : ℝ => f (t, s)) a ∂ν) =
      directionalDensityDerivativeL1 ν f (0, 1) a := by
  unfold directionalDensityDerivativeL1
  rw [integral_prod _ (integrable_directionalDensityDerivative
    (μ := ν.prod volume) hf hc (0, 1) a).norm]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by
      have hline := iteratedDeriv_affine_line_eq_directional hf (0, 1) (t, 0) a s
      simpa only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk,
        add_zero, zero_add] using congrArg norm hline

omit [SecondCountableTopology Z] [SFinite ν] in
theorem integrable_affine_line_scaledDensityDerivativeCost
    {f : Z × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (h : ℝ) :
    Integrable (fun t : Z => scaledDensityDerivativeCost (fun s : ℝ => f (t, s)) 2 h) ν :=
  integrable_finsetSum _ fun a _ =>
    (integrable_affine_line_densityDerivativeL1 ν hf hc a).const_mul _

omit [SecondCountableTopology Z] in
theorem integral_affine_line_scaledDensityDerivativeCost
    {f : Z × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (κ h : ℝ) (q : ℕ) :
    (∫ t : Z, (κ * h)⁻¹ ^ q *
      scaledDensityDerivativeCost (fun s : ℝ => f (t, s)) 2 h ∂ν) =
        directionalDensityCost ν f κ h q := by
  rw [integral_const_mul]
  unfold scaledDensityDerivativeCost directionalDensityCost
  congr 1
  rw [integral_finsetSum _ (fun a _ =>
    (integrable_affine_line_densityDerivativeL1 ν hf hc a).const_mul _)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul, integral_affine_line_densityDerivativeL1 ν hf hc a]

end HighDimensionalNeumannPolya
