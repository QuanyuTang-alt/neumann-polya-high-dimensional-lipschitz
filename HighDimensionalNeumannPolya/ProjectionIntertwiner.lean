module

public import HighDimensionalNeumannPolya.SmoothIntertwiner

/-!
Self-adjointness controls the reference commutator from the two
defects used in the manuscript: `A * P - P * B` and `A * (1 - P)`.
No Hilbert--Schmidt hypothesis on `A - B` is needed.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem projectionGenerator_commutator_control
    {A B P : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hP : IsSelfAdjoint P)
    (hC : IsHilbertSchmidt (A * P - P * B))
    (hO : IsHilbertSchmidt (A * (1 - P))) :
    IsHilbertSchmidt (B * P - P * B) ∧
      hilbertSchmidtNorm (B * P - P * B) ≤
        2 * hilbertSchmidtNorm (A * P - P * B) +
          2 * hilbertSchmidtNorm (A * (1 - P)) := by
  let C := A * P - P * B
  let O := A * (1 - P)
  have he : B * P - P * B = (C - C.adjoint) + (O - O.adjoint) := by
    have hm (X Y : H →L[ℂ] H) : (X * Y).adjoint = Y.adjoint * X.adjoint :=
      ContinuousLinearMap.adjoint_comp X Y
    simp only [C, O, map_sub, hm, ContinuousLinearMap.adjoint_one,
      hA.adjoint_eq, hB.adjoint_eq, hP.adjoint_eq]
    noncomm_ring
  rw [he]
  refine ⟨(hC.sub hC.adjoint).add (hO.sub hO.adjoint), ?_⟩
  calc
    _ ≤ hilbertSchmidtNorm (C - C.adjoint) + hilbertSchmidtNorm (O - O.adjoint) :=
      hilbertSchmidtNorm_add_le (hC.sub hC.adjoint) (hO.sub hO.adjoint)
    _ ≤ (hilbertSchmidtNorm C + hilbertSchmidtNorm C.adjoint) +
        (hilbertSchmidtNorm O + hilbertSchmidtNorm O.adjoint) :=
      add_le_add (hilbertSchmidtNorm_sub_le hC hC.adjoint)
        (hilbertSchmidtNorm_sub_le hO hO.adjoint)
    _ = _ := by
      rw [hilbertSchmidtNorm_adjoint, hilbertSchmidtNorm_adjoint]
      dsimp only [C, O]
      ring

theorem operatorFourierFirst_twoDefect_control {w : ℝ → ℂ} (hw : Integrable w)
    {A B P : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hP : IsSelfAdjoint P)
    (hC : IsHilbertSchmidt (A * P - P * B))
    (hO : IsHilbertSchmidt (A * (1 - P))) :
    IsHilbertSchmidt (operatorFourierFirst w A - operatorFourierFirst w B * P) ∧
      hilbertSchmidtNorm (operatorFourierFirst w A - operatorFourierFirst w B * P) ≤
        3 * (∫ u : ℝ, ‖w u‖) *
          (hilbertSchmidtNorm (A * P - P * B) + hilbertSchmidtNorm (A * (1 - P))) := by
  have hcomm := projectionGenerator_commutator_control hA hB hP hC hO
  have h := operatorFourierFirst_projection_control hw hA hB P hC hO hcomm.1
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ (∫ u : ℝ, ‖w u‖) *
        (hilbertSchmidtNorm (A * P - P * B) + hilbertSchmidtNorm (A * (1 - P)) +
          (2 * hilbertSchmidtNorm (A * P - P * B) +
            2 * hilbertSchmidtNorm (A * (1 - P)))) := by
      gcongr
      exact hcomm.2
    _ = _ := by ring

theorem smoothCfc_twoDefect_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    {A B P : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hP : IsSelfAdjoint P)
    (hC : IsHilbertSchmidt (A * P - P * B))
    (hO : IsHilbertSchmidt (A * (1 - P))) :
    IsHilbertSchmidt (cfc (fun z : ℂ => f z.re) A -
      cfc (fun z : ℂ => f z.re) B * P) ∧
      hilbertSchmidtNorm (cfc (fun z : ℂ => f z.re) A -
        cfc (fun z : ℂ => f z.re) B * P) ≤
          (3 * (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖)) *
            (hilbertSchmidtNorm (A * P - P * B) + hilbertSchmidtNorm (A * (1 - P))) := by
  have h := operatorFourierFirst_twoDefect_control
    (smoothFirstFourierWeight_integrable hf hcomp) hA hB hP hC hO
  rw [operatorFourierFirst_eq_smooth_primitive hf hcomp hf₀ hA,
    operatorFourierFirst_eq_smooth_primitive hf hcomp hf₀ hB,
    smoothFirstFourierWeight_norm_integral] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  ring

end HighDimensionalNeumannPolya
