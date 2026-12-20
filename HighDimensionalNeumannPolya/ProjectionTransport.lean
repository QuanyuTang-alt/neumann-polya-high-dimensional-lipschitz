module

public import HighDimensionalNeumannPolya.ProjectedTraceLog
public import HighDimensionalNeumannPolya.FiniteRankInverseReduction

/-!
Nearby analytic idempotents are transported to the range of the
base idempotent by an actual invertible analytic operator. Compressing
the transported family gives a family on a fixed finite-dimensional
space, including at nonreal parameters.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

section Ring

variable {R : Type*} [Ring R]

def projectionTransport (P Q : R) : R :=
  Q * P + (1 - Q) * (1 - P)

theorem projectionTransport_self (P : R) (hP : P * P = P) :
    projectionTransport P P = 1 := by
  unfold projectionTransport
  noncomm_ring [hP]

theorem projectionTransport_intertwines (P Q : R)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    projectionTransport P Q * P = Q * projectionTransport P Q := by
  unfold projectionTransport
  noncomm_ring [hP, hQ]
  rw [← mul_assoc, hQ]
  module

theorem inverse_projectionTransport_intertwines (P Q : R)
    (hP : P * P = P) (hQ : Q * Q = Q)
    (hu : IsUnit (projectionTransport P Q)) :
    Ring.inverse (projectionTransport P Q) * Q =
      P * Ring.inverse (projectionTransport P Q) := by
  apply (Ring.inverse_mul_eq_iff_eq_mul (projectionTransport P Q)
    Q (P * Ring.inverse (projectionTransport P Q)) hu).mpr
  rw [← mul_assoc, projectionTransport_intertwines P Q hP hQ,
    mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

theorem projectionTransport_conjugate_commutes (P Q A : R)
    (hP : P * P = P) (hQ : Q * Q = Q)
    (hc : A * Q = Q * A) (hu : IsUnit (projectionTransport P Q)) :
    (Ring.inverse (projectionTransport P Q) * A * projectionTransport P Q) * P =
      P * (Ring.inverse (projectionTransport P Q) * A * projectionTransport P Q) := by
  let U := projectionTransport P Q
  have hUP : U * P = Q * U := projectionTransport_intertwines P Q hP hQ
  have hVQ : Ring.inverse U * Q = P * Ring.inverse U :=
    inverse_projectionTransport_intertwines P Q hP hQ hu
  change (Ring.inverse U * A * U) * P = P * (Ring.inverse U * A * U)
  calc
    _ = Ring.inverse U * (A * (U * P)) := by simp only [mul_assoc]
    _ = Ring.inverse U * ((A * Q) * U) := by rw [hUP, mul_assoc]
    _ = (Ring.inverse U * Q) * A * U := by rw [hc]; simp only [mul_assoc]
    _ = _ := by rw [hVQ]; simp only [mul_assoc]

end Ring

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem analyticAt_projectionTransport {Q : ℂ → H →L[ℂ] H} {z : ℂ}
    (hQ : AnalyticAt ℂ Q z) (P : H →L[ℂ] H) :
    AnalyticAt ℂ (fun w => projectionTransport P (Q w)) z :=
  (hQ.mul analyticAt_const).add
    ((analyticAt_const.sub hQ).mul analyticAt_const)

theorem eventually_projectionTransport_isUnit {Q : ℂ → H →L[ℂ] H} {z : ℂ}
    (hQ : AnalyticAt ℂ Q z) (hQ₀ : Q z * Q z = Q z) :
    ∀ᶠ w in 𝓝 z, IsUnit (projectionTransport (Q z) (Q w)) := by
  have hu : IsUnit (projectionTransport (Q z) (Q z)) := by
    rw [projectionTransport_self _ hQ₀]
    exact isUnit_one
  exact (analyticAt_projectionTransport hQ (Q z)).continuousAt.preimage_mem_nhds
    (Units.isOpen.mem_nhds hu)

theorem analyticAt_inverse_projectionTransport {Q : ℂ → H →L[ℂ] H} {z : ℂ}
    (hQ : AnalyticAt ℂ Q z) (hQ₀ : Q z * Q z = Q z) :
    AnalyticAt ℂ (fun w => Ring.inverse (projectionTransport (Q z) (Q w))) z := by
  have hu : IsUnit (projectionTransport (Q z) (Q z)) := by
    rw [projectionTransport_self _ hQ₀]
    exact isUnit_one
  have hi : AnalyticAt ℂ Ring.inverse (projectionTransport (Q z) (Q z)) := by
    simpa only [hu.unit_spec] using analyticAt_inverse (𝕜 := ℂ) hu.unit
  exact hi.comp (f := fun w => projectionTransport (Q z) (Q w))
    (analyticAt_projectionTransport hQ (Q z))

def transportedOperator (P Q A : H →L[ℂ] H) : H →L[ℂ] H :=
  Ring.inverse (projectionTransport P Q) * A * projectionTransport P Q

omit [CompleteSpace H] in
theorem transportedOperator_self (P A : H →L[ℂ] H) (hP : P * P = P) :
    transportedOperator P P A = A := by
  simp only [transportedOperator, projectionTransport_self P hP,
    Ring.inverse_one, one_mul, mul_one]

theorem analyticAt_transportedOperator {A Q : ℂ → H →L[ℂ] H} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hQ : AnalyticAt ℂ Q z) (hQ₀ : Q z * Q z = Q z) :
    AnalyticAt ℂ (fun w => transportedOperator (Q z) (Q w) (A w)) z :=
  ((analyticAt_inverse_projectionTransport hQ hQ₀).mul hA).mul
    (analyticAt_projectionTransport hQ (Q z))

def fixedProjectionCompression (P A : H →L[ℂ] H) : P.range →L[ℂ] P.range :=
  (P.codRestrict P.range (fun v => ⟨v, rfl⟩)).comp (A.comp P.range.subtypeL)

omit [CompleteSpace H] in
@[simp] theorem fixedProjectionCompression_apply (P A : H →L[ℂ] H) (v : P.range) :
    (fixedProjectionCompression P A v : H) = P (A v) := rfl

def fixedProjectionCompressionLinear (P : H →L[ℂ] H) :
    (H →L[ℂ] H) →L[ℂ] (P.range →L[ℂ] P.range) :=
  (ContinuousLinearMap.compL ℂ P.range H P.range
    (P.codRestrict P.range (fun v => ⟨v, rfl⟩))).comp
      ((ContinuousLinearMap.compL ℂ P.range H H).flip P.range.subtypeL)

omit [CompleteSpace H] in
@[simp] theorem fixedProjectionCompressionLinear_apply (P A : H →L[ℂ] H) :
    fixedProjectionCompressionLinear P A = fixedProjectionCompression P A := rfl

omit [CompleteSpace H] in
set_option backward.isDefEq.respectTransparency.types false in
theorem analyticAt_fixedProjectionCompression {A : ℂ → H →L[ℂ] H} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (P : H →L[ℂ] H) :
    AnalyticAt ℂ (fun w => fixedProjectionCompression P (A w)) z := by
  have hc := ContinuousLinearMap.analyticAt
    (𝕜 := ℂ) (E := H →L[ℂ] H) (F := P.range →L[ℂ] P.range)
    (fixedProjectionCompressionLinear P) (A z)
  exact hc.comp (f := A) hA

theorem analyticAt_fixedTransportedCompression {A Q : ℂ → H →L[ℂ] H} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hQ : AnalyticAt ℂ Q z) (hQ₀ : Q z * Q z = Q z) :
    AnalyticAt ℂ (fun w => fixedProjectionCompression (Q z)
      (transportedOperator (Q z) (Q w) (A w))) z :=
  analyticAt_fixedProjectionCompression (analyticAt_transportedOperator hA hQ hQ₀) (Q z)

end HighDimensionalNeumannPolya
