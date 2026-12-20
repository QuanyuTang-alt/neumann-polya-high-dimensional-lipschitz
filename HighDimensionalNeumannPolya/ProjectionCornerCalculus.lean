module

public import HighDimensionalNeumannPolya.SmoothIntertwiner
public import HighDimensionalNeumannPolya.LinearTraceFactors

/-!
Diagonal and off-diagonal parts relative to an orthogonal projection.
Exact smooth intertwining identifies the compressed functional calculus
without a Hilbert--Schmidt assumption on the whole free multiplier.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem smoothCfc_intertwiner_eq {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] H) (hJ : A * J = J * B) :
    cfc (fun z : ℂ => f z.re) A * J = J * cfc (fun z : ℂ => f z.re) B := by
  rw [← operatorFourierFirst_eq_smooth_primitive hf hcomp hf₀ hA,
    ← operatorFourierFirst_eq_smooth_primitive hf hcomp hf₀ hB]
  have he (u : ℝ) : waveTaylorFirst A u * J = J * waveTaylorFirst B u := by
    apply sub_eq_zero.mp
    rw [waveTaylorFirst_intertwiner, hJ, sub_self]
    simp only [mul_zero, zero_mul, intervalIntegral.integral_zero]
  rw [operatorFourierFirst, operatorFourierFirst,
    ← integral_mul_const_of_integrable
      (operatorFourierFirst_integrable (smoothFirstFourierWeight_integrable hf hcomp) hA),
    ← integral_const_mul_of_integrable
      (operatorFourierFirst_integrable (smoothFirstFourierWeight_integrable hf hcomp) hB)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, he]

def projectionCorner (P b : H →L[ℂ] H) : H →L[ℂ] H := P * b * P

def projectionDiagonal (P b : H →L[ℂ] H) : H →L[ℂ] H :=
  P * b * P + (1 - P) * b * (1 - P)

def projectionOffDiagonal (P b : H →L[ℂ] H) : H →L[ℂ] H :=
  P * b * (1 - P) + (1 - P) * b * P

omit [CompleteSpace H] in
theorem projectionDiagonal_add_offDiagonal (P b : H →L[ℂ] H) :
    projectionDiagonal P b + projectionOffDiagonal P b = b := by
  simp only [projectionDiagonal, projectionOffDiagonal]
  noncomm_ring

omit [CompleteSpace H] in
theorem projectionOffDiagonal_eq_commutators {P b : H →L[ℂ] H}
    (hP : P * P = P) :
    projectionOffDiagonal P b = (b * P - P * b) * P - P * (b * P - P * b) := by
  have hPP (X : H →L[ℂ] H) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
  simp only [projectionOffDiagonal, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hP, hPP]
  abel

theorem projectionCorner_selfAdjoint {P b : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) (hb : IsSelfAdjoint b) :
    IsSelfAdjoint (projectionCorner P b) := by
  exact hb.conjugate_self hP

theorem projectionDiagonal_selfAdjoint {P b : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) (hb : IsSelfAdjoint b) :
    IsSelfAdjoint (projectionDiagonal P b) :=
  (hb.conjugate_self hP).add (hb.conjugate_self (IsSelfAdjoint.one _ |>.sub hP))

theorem projectionOffDiagonal_selfAdjoint {P b : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) (hb : IsSelfAdjoint b) :
    IsSelfAdjoint (projectionOffDiagonal P b) := by
  have he : projectionOffDiagonal P b = b - projectionDiagonal P b := by
    exact eq_sub_iff_add_eq.mpr
      ((add_comm _ _).trans (projectionDiagonal_add_offDiagonal P b))
  rw [he]
  exact hb.sub (projectionDiagonal_selfAdjoint hP hb)

theorem projectionOffDiagonal_control {P b : H →L[ℂ] H}
    (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    (hC : IsHilbertSchmidt (b * P - P * b)) :
    IsHilbertSchmidt (projectionOffDiagonal P b) ∧
      hilbertSchmidtNorm (projectionOffDiagonal P b) ≤
        2 * hilbertSchmidtNorm (b * P - P * b) := by
  rw [projectionOffDiagonal_eq_commutators hP]
  exact ⟨(hC.comp_right P).sub (hC.comp_left P),
    (hilbertSchmidtNorm_sub_le (hC.comp_right P) (hC.comp_left P)).trans
      ((add_le_add (hilbertSchmidtNorm_mul_contraction_right hC hnP)
        (hilbertSchmidtNorm_mul_contraction_left hC hnP)).trans_eq (by ring))⟩

omit [CompleteSpace H] in
theorem projectionCorner_mul_complement {P b : H →L[ℂ] H} (hP : P * P = P) :
    projectionCorner P b * (1 - P) = 0 := by
  simp only [projectionCorner, mul_sub, mul_one, mul_assoc, hP, sub_self]

omit [CompleteSpace H] in
theorem projectionCorner_mul_projection {P b : H →L[ℂ] H} (hP : P * P = P) :
    projectionCorner P b * P = projectionCorner P b := by
  simp only [projectionCorner, mul_assoc, hP]

omit [CompleteSpace H] in
theorem projectionDiagonal_mul_projection {P b : H →L[ℂ] H} (hP : P * P = P) :
    projectionDiagonal P b * P = projectionCorner P b ∧
      P * projectionDiagonal P b = projectionCorner P b := by
  have hQ : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hQ' : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have hPP (X : H →L[ℂ] H) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
  have hPQ (X : H →L[ℂ] H) : P * ((1 - P) * X) = 0 := by
    rw [← mul_assoc, hQ', zero_mul]
  constructor
  · simp only [projectionDiagonal, projectionCorner, add_mul, mul_assoc, hP, hQ,
      mul_zero, add_zero]
  · simp only [projectionDiagonal, projectionCorner, mul_add, mul_assoc, hPP, hPQ,
      add_zero]

theorem smoothCfc_projectionCorner {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    {P b : H →L[ℂ] H} (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (hb : IsSelfAdjoint b) :
    cfc (fun z : ℂ => f z.re) (projectionCorner P b) =
      P * cfc (fun z : ℂ => f z.re) (projectionDiagonal P b) * P := by
  have hA := projectionCorner_selfAdjoint hP hb
  have hB := projectionDiagonal_selfAdjoint hP hb
  have hs := smoothCfc_intertwiner_eq hf hcomp hf₀ hA (IsSelfAdjoint.zero _)
    (1 - P) (by rw [projectionCorner_mul_complement hPP, mul_zero])
  simp only [cfc_apply_zero, Complex.zero_re, hf₀, map_zero, mul_zero] at hs
  have hright : cfc (fun z : ℂ => f z.re) (projectionCorner P b) * P =
      cfc (fun z : ℂ => f z.re) (projectionCorner P b) := by
    rw [mul_sub, mul_one] at hs
    exact (sub_eq_zero.mp hs).symm
  have hi := smoothCfc_intertwiner_eq hf hcomp hf₀ hA hB P
    ((projectionCorner_mul_projection hPP).trans
      (projectionDiagonal_mul_projection hPP).2.symm)
  have hiP := congrArg (fun X : H →L[ℂ] H => X * P) hi
  rw [hright, hright] at hiP
  exact hiP

end HighDimensionalNeumannPolya
