module

public import HighDimensionalNeumannPolya.CompactBanachInverse
public import HighDimensionalNeumannPolya.CompactCircleIntegral
public import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
The circle resolvent is an analytic curve in the supremum norm.
Integrating that curve gives the literal Riesz circle operator with
analytic dependence on the original operator parameter.
-/

@[expose] public noncomputable section

open Set Metric
open Filter
open scoped Topology BoundedContinuousFunction

namespace HighDimensionalNeumannPolya

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def boundedConstantLinear (α : Type*) [TopologicalSpace α] :
    B →L[ℂ] (α →ᵇ B) :=
  (show B →ₗ[ℂ] (α →ᵇ B) from
    { toFun := BoundedContinuousFunction.const α
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1 fun b => by
        change ‖BoundedContinuousFunction.const α b‖ ≤ 1 * ‖b‖
        rw [one_mul]
        exact BoundedContinuousFunction.norm_const_le b

def circleCoordinate (c : ℂ) (R : ℝ) : sphere c R →ᵇ B :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z => algebraMap ℂ B (z : ℂ),
      (continuous_algebraMap ℂ B).comp continuous_subtype_val⟩

def circleDenominator (c : ℂ) (R : ℝ) (A : B) : sphere c R →ᵇ B :=
  circleCoordinate c R - boundedConstantLinear (sphere c R) A

omit [CompleteSpace B] in
theorem circleDenominator_apply (c : ℂ) (R : ℝ) (A : B) (z : sphere c R) :
    circleDenominator c R A z = algebraMap ℂ B (z : ℂ) - A := rfl

def circleResolvent (c : ℂ) (R : ℝ) (A : B) : sphere c R →ᵇ B :=
  Ring.inverse (circleDenominator c R A)

theorem circleResolvent_apply (c : ℂ) (R : ℝ) (A : B)
    (hu : ∀ z ∈ sphere c R, z ∈ resolventSet ℂ A) (z : sphere c R) :
    circleResolvent c R A z = resolvent A (z : ℂ) := by
  apply compactBoundedFunction_inverse_apply (circleDenominator c R A) _ z
  intro q
  exact hu q q.property

theorem analyticAt_circleResolvent {A : ℂ → B} {w : ℂ}
    (hA : AnalyticAt ℂ A w) (c : ℂ) (R : ℝ)
    (hu : ∀ z ∈ sphere c R, z ∈ resolventSet ℂ (A w)) :
    AnalyticAt ℂ (fun v => circleResolvent c R (A v)) w := by
  apply analyticAt_compactBoundedFunction_inverse
    (analyticAt_const.sub
      (((boundedConstantLinear (sphere c R)).analyticAt (A w)).comp hA))
  intro z
  exact hu z z.property

theorem eventually_circle_resolvent {A : ℂ → B} {w : ℂ}
    (hA : AnalyticAt ℂ A w) (c : ℂ) (R : ℝ)
    (hu : ∀ z ∈ sphere c R, z ∈ resolventSet ℂ (A w)) :
    ∀ᶠ v in 𝓝 w, ∀ z ∈ sphere c R, z ∈ resolventSet ℂ (A v) := by
  have hd : AnalyticAt ℂ (fun v => circleDenominator c R (A v)) w :=
    analyticAt_const.sub
      (((boundedConstantLinear (B := B) (sphere c R)).analyticAt (A w)).comp
        (f := A) hA)
  have hu₀ : IsUnit (circleDenominator c R (A w)) :=
    compactBoundedFunction_isUnit _ fun z => hu z z.property
  have hn := hd.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hu₀)
  filter_upwards [hn] with v hv z hz
  exact (compactBoundedFunction_isUnit_iff (circleDenominator c R (A v))).mp hv ⟨z, hz⟩

def rieszCircleOperator (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (A : B) : B :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • compactCircleIntegral c hR (circleResolvent c R A)

theorem rieszCircleOperator_eq_integral (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (A : B) (hu : ∀ z ∈ sphere c R, z ∈ resolventSet ℂ A) :
    rieszCircleOperator c hR A =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(c, R), resolvent A z := by
  unfold rieszCircleOperator
  rw [compactCircleIntegral_apply]
  congr 1
  apply circleIntegral.integral_congr hR
  intro z hz
  rw [circleFunctionExtension_apply c R _ ⟨z, hz⟩,
    circleResolvent_apply c R A hu ⟨z, hz⟩]

theorem analyticAt_rieszCircleOperator {A : ℂ → B} {w : ℂ}
    (hA : AnalyticAt ℂ A w) (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ z ∈ sphere c R, z ∈ resolventSet ℂ (A w)) :
    AnalyticAt ℂ (fun v => rieszCircleOperator c hR (A v)) w := by
  have hr : AnalyticAt ℂ (fun v => circleResolvent c R (A v)) w :=
    analyticAt_circleResolvent hA c R hu
  have hp : AnalyticAt ℂ (fun v =>
      compactCircleIntegral c hR (circleResolvent c R (A v))) w :=
    ((compactCircleIntegral (E := B) c hR).analyticAt (circleResolvent c R (A w))).comp
      (f := fun v => circleResolvent c R (A v)) hr
  exact hp.const_smul (c := (2 * Real.pi * Complex.I : ℂ)⁻¹)

end HighDimensionalNeumannPolya
