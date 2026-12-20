module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
Pointwise invertibility on a compact space gives invertibility in the
Banach algebra of bounded continuous functions. The inverse is the
literal pointwise ring inverse, and analytic parameter dependence is
in the supremum norm.
-/

@[expose] public noncomputable section

open scoped BoundedContinuousFunction

namespace HighDimensionalNeumannPolya

variable {α R : Type*} [TopologicalSpace α] [CompactSpace α]
  [NormedRing R] [CompleteSpace R]

theorem compactBoundedFunction_isUnit (f : α →ᵇ R)
    (hf : ∀ x, IsUnit (f x)) : IsUnit f := by
  have hu : IsUnit f.toContinuousMap :=
    f.toContinuousMap.isUnit_iff_forall_isUnit.mpr hf
  let g : α →ᵇ R :=
    BoundedContinuousFunction.mkOfCompact (Ring.inverse f.toContinuousMap)
  apply isUnit_iff_exists.mpr
  refine ⟨g, ?_, ?_⟩
  · ext x
    exact congrArg (fun k : C(α, R) => k x)
      (Ring.mul_inverse_cancel _ hu)
  · ext x
    exact congrArg (fun k : C(α, R) => k x)
      (Ring.inverse_mul_cancel _ hu)

theorem compactBoundedFunction_isUnit_iff (f : α →ᵇ R) :
    IsUnit f ↔ ∀ x, IsUnit (f x) := by
  refine ⟨fun hf => ?_, compactBoundedFunction_isUnit f⟩
  have hu : IsUnit f.toContinuousMap :=
    hf.map (BoundedContinuousFunction.toContinuousMapMonoidHom α R)
  exact f.toContinuousMap.isUnit_iff_forall_isUnit.mp hu

theorem compactBoundedFunction_inverse_apply (f : α →ᵇ R)
    (hf : ∀ x, IsUnit (f x)) (x : α) :
    Ring.inverse f x = Ring.inverse (f x) := by
  have h := congrArg (fun k : α →ᵇ R => k x)
    (Ring.inverse_mul_cancel _ (compactBoundedFunction_isUnit f hf))
  change Ring.inverse f x * f x = 1 at h
  apply (hf x).mul_left_inj.mp
  rw [h, Ring.inverse_mul_cancel _ (hf x)]

variable [NormedAlgebra ℂ R]

theorem analyticAt_compactBoundedFunction_inverse
    {f : ℂ → α →ᵇ R} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hu : ∀ x, IsUnit (f z x)) :
    AnalyticAt ℂ (fun w => Ring.inverse (f w)) z := by
  have hunit := compactBoundedFunction_isUnit (f z) hu
  have hi : AnalyticAt ℂ Ring.inverse (f z) := by
    simpa only [hunit.unit_spec] using (analyticAt_inverse (𝕜 := ℂ) hunit.unit)
  exact hi.comp hf

end HighDimensionalNeumannPolya
