module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
Circle integration is a bounded complex-linear map on bounded
continuous functions on the actual circle. Its definition uses the
standard circle integral and does not depend on values off the circle.
-/

@[expose] public noncomputable section

open Set Metric
open scoped BoundedContinuousFunction

namespace HighDimensionalNeumannPolya

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def circleFunctionExtension (c : ℂ) (R : ℝ)
    (f : sphere c R →ᵇ E) (z : ℂ) : E := by
  classical
  exact if hz : z ∈ sphere c R then f ⟨z, hz⟩ else 0

omit [NormedSpace ℂ E] in
theorem circleFunctionExtension_apply (c : ℂ) (R : ℝ)
    (f : sphere c R →ᵇ E) (z : sphere c R) :
    circleFunctionExtension c R f z = f z := by
  simp only [circleFunctionExtension, z.property, ↓reduceDIte]

omit [NormedSpace ℂ E] in
theorem circleFunctionExtension_continuousOn (c : ℂ) (R : ℝ)
    (f : sphere c R →ᵇ E) :
    ContinuousOn (circleFunctionExtension c R f) (sphere c R) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (sphere c R).domRestrict (circleFunctionExtension c R f) = f := by
    funext z
    exact circleFunctionExtension_apply c R f z
  rw [he]
  exact f.continuous

omit [NormedSpace ℂ E] in
theorem circleFunctionExtension_integrable (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (f : sphere c R →ᵇ E) :
    CircleIntegrable (circleFunctionExtension c R f) c R :=
  (circleFunctionExtension_continuousOn c R f).circleIntegrable hR

def compactCircleIntegralLinear (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (sphere c R →ᵇ E) →ₗ[ℂ] E where
  toFun f := ∮ z in C(c, R), circleFunctionExtension c R f z
  map_add' f g := by
    calc
      _ = ∮ z in C(c, R),
          circleFunctionExtension c R f z + circleFunctionExtension c R g z := by
        apply circleIntegral.integral_congr hR
        intro z hz
        change circleFunctionExtension c R (f + g) z =
          circleFunctionExtension c R f z + circleFunctionExtension c R g z
        rw [circleFunctionExtension_apply c R (f + g) ⟨z, hz⟩,
          circleFunctionExtension_apply c R f ⟨z, hz⟩,
          circleFunctionExtension_apply c R g ⟨z, hz⟩]
        rfl
      _ = _ := circleIntegral.integral_add
        (circleFunctionExtension_integrable c hR f)
        (circleFunctionExtension_integrable c hR g)
  map_smul' a f := by
    calc
      _ = ∮ z in C(c, R), a • circleFunctionExtension c R f z := by
        apply circleIntegral.integral_congr hR
        intro z hz
        change circleFunctionExtension c R (a • f) z =
          a • circleFunctionExtension c R f z
        rw [circleFunctionExtension_apply c R (a • f) ⟨z, hz⟩,
          circleFunctionExtension_apply c R f ⟨z, hz⟩]
        rfl
      _ = _ := circleIntegral.integral_smul a _ c R

def compactCircleIntegral (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (sphere c R →ᵇ E) →L[ℂ] E :=
  (compactCircleIntegralLinear c hR).mkContinuous (2 * Real.pi * R) fun f =>
    circleIntegral.norm_integral_le_of_norm_le_const hR fun z hz => by
      rw [circleFunctionExtension_apply c R f ⟨z, hz⟩]
      exact f.norm_coe_le_norm ⟨z, hz⟩

theorem compactCircleIntegral_apply (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (f : sphere c R →ᵇ E) :
    compactCircleIntegral c hR f =
      ∮ z in C(c, R), circleFunctionExtension c R f z := rfl

theorem compactCircleIntegral_norm_le (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (f : sphere c R →ᵇ E) :
    ‖compactCircleIntegral c hR f‖ ≤ 2 * Real.pi * R * ‖f‖ :=
  circleIntegral.norm_integral_le_of_norm_le_const hR fun z hz => by
    rw [circleFunctionExtension_apply c R f ⟨z, hz⟩]
    exact f.norm_coe_le_norm ⟨z, hz⟩

end HighDimensionalNeumannPolya
