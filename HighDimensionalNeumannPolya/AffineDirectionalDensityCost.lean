module

public import HighDimensionalNeumannPolya.DirectionalDensityCost

/-!
An actual affine coordinate chart transfers the transverse line cost
to directional derivatives on the original parameter space.
The original density and all its derivatives are integrated against
the original measure.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace HighDimensionalNeumannPolya

variable {P Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z]

def parameterDirectionalDensityDerivativeL1 (μ : Measure P)
    (ρ : P → ℂ) (v : P) (a : ℕ) : ℝ :=
  ∫ p, ‖directionalDensityDerivative ρ v a p‖ ∂μ

def parameterDirectionalDensityCost (μ : Measure P)
    (ρ : P → ℂ) (v : P) (κ h : ℝ) (q : ℕ) : ℝ :=
  (κ * h)⁻¹ ^ q * ∑ a ∈ Finset.range 4,
    h ^ a * parameterDirectionalDensityDerivativeL1 μ ρ v a

omit [MeasurableSpace P] [BorelSpace P] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] in
theorem iteratedDeriv_directional_chart
    {ρ : P → ℂ} (hρ : ContDiff ℝ ∞ ρ) (e : (Z × ℝ) ≃L[ℝ] P)
    (a : ℕ) (t : Z) (s : ℝ) :
    iteratedDeriv a (fun u : ℝ => ρ (e (t, u))) s =
      directionalDensityDerivative ρ (e (0, 1)) a (e (t, s)) := by
  have heval (u : ℝ) : e (t, 0) + u • e (0, 1) = e (t, u) := by
    rw [← map_smul, ← map_add]
    simp
  have hcurve : (fun u : ℝ => ρ (e (t, u))) =
      fun u : ℝ => ρ (e (t, 0) + u • e (0, 1)) := by
    funext u
    rw [heval]
  rw [hcurve]
  simpa only [heval] using
    iteratedDeriv_affine_line_eq_directional hρ (e (0, 1)) (e (t, 0)) a s

omit [MeasurableSpace P] [BorelSpace P] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] in
theorem directionalDensityDerivative_chart
    {ρ : P → ℂ} (hρ : ContDiff ℝ ∞ ρ) (e : (Z × ℝ) ≃L[ℝ] P)
    (a : ℕ) (p : Z × ℝ) :
    directionalDensityDerivative (ρ ∘ e) (0, 1) a p =
      directionalDensityDerivative ρ (e (0, 1)) a (e p) := by
  have hp : ContDiff ℝ ∞ (ρ ∘ e) := hρ.comp e.contDiff
  have h₁ := iteratedDeriv_directional_chart hρ e a p.1 p.2
  have h₂ := iteratedDeriv_affine_line_eq_directional hp (0, 1) (p.1, 0) a p.2
  simp only [Function.comp_def, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one,
    Prod.mk_add_mk, add_zero, zero_add] at h₂
  exact h₂.symm.trans h₁

omit [SecondCountableTopology Z] in
theorem directionalDensityDerivativeL1_chart
    (μ : Measure P) (ν : Measure Z) [SFinite ν]
    [IsFiniteMeasureOnCompacts (ν.prod (volume : Measure ℝ))]
    {ρ : P → ℂ} (hρ : ContDiff ℝ ∞ ρ)
    (e : (Z × ℝ) ≃L[ℝ] P) (he : MeasurePreserving e (ν.prod volume) μ) (a : ℕ) :
    directionalDensityDerivativeL1 ν (ρ ∘ e) (0, 1) a =
      parameterDirectionalDensityDerivativeL1 μ ρ (e (0, 1)) a := by
  unfold directionalDensityDerivativeL1 parameterDirectionalDensityDerivativeL1
  simp_rw [directionalDensityDerivative_chart hρ e]
  let eM := e.toHomeomorph.toMeasurableEquiv
  have heM : MeasurePreserving eM (ν.prod volume) μ := he
  exact heM.integral_comp'
    (fun p : P => ‖directionalDensityDerivative ρ (e (0, 1)) a p‖)

omit [SecondCountableTopology Z] in
theorem integral_scaledDensityDerivativeCost_directional_chart
    (μ : Measure P) (ν : Measure Z) [SFinite ν]
    [IsFiniteMeasureOnCompacts (ν.prod (volume : Measure ℝ))]
    {ρ : P → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (e : (Z × ℝ) ≃L[ℝ] P) (he : MeasurePreserving e (ν.prod volume) μ)
    (κ h : ℝ) (q : ℕ) :
    (∫ t : Z, (κ * h)⁻¹ ^ q *
      scaledDensityDerivativeCost (fun s : ℝ => ρ (e (t, s))) 2 h ∂ν) =
        parameterDirectionalDensityCost μ ρ (e (0, 1)) κ h q := by
  have hp : ContDiff ℝ ∞ (ρ ∘ e) := hρ.comp e.contDiff
  have hpc : HasCompactSupport (ρ ∘ e) := hc.comp_homeomorph e.toHomeomorph
  change (∫ t : Z, (κ * h)⁻¹ ^ q *
    scaledDensityDerivativeCost (fun s : ℝ => (ρ ∘ e) (t, s)) 2 h ∂ν) = _
  rw [integral_affine_line_scaledDensityDerivativeCost ν hp hpc κ h q]
  unfold directionalDensityCost parameterDirectionalDensityCost
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [directionalDensityDerivativeL1_chart μ ν hρ e he a]

end HighDimensionalNeumannPolya
