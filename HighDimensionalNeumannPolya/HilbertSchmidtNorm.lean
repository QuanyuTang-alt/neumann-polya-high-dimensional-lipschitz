module

public import HighDimensionalNeumannPolya.HilbertSchmidtNuclear
public import HighDimensionalNeumannPolya.TraceIdealOperators

/-!
Real Hilbert--Schmidt norms and the two-factor nuclear estimate.
Finiteness is stated explicitly whenever the extended norm is converted
to a real number. Fixed Hilbert--Schmidt sandwiches are continuous
linear maps from bounded operators to the nuclear Banach space.
-/

@[expose] public noncomputable section

open scoped ENNReal
open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [CompleteSpace H] [CompleteSpace K] [CompleteSpace L]

def hilbertSchmidtNorm (A : H →L[ℂ] K) : ℝ := Real.sqrt (hilbertSchmidtSq A).toReal

omit [CompleteSpace H] [CompleteSpace K] in
theorem hilbertSchmidtNorm_nonneg (A : H →L[ℂ] K) : 0 ≤ hilbertSchmidtNorm A :=
  Real.sqrt_nonneg _

omit [CompleteSpace H] [CompleteSpace K] in
theorem hilbertSchmidtNorm_sq (A : H →L[ℂ] K) :
    hilbertSchmidtNorm A ^ 2 = (hilbertSchmidtSq A).toReal :=
  Real.sq_sqrt ENNReal.toReal_nonneg

theorem hilbertSchmidtNorm_adjoint (A : H →L[ℂ] K) :
    hilbertSchmidtNorm A.adjoint = hilbertSchmidtNorm A := by
  rw [hilbertSchmidtNorm, hilbertSchmidtNorm, hilbertSchmidtSq_adjoint]

omit [CompleteSpace H] [CompleteSpace K] in
theorem ofReal_hilbertSchmidtNorm_sq {A : H →L[ℂ] K} (hA : IsHilbertSchmidt A) :
    ENNReal.ofReal (hilbertSchmidtNorm A ^ 2) = hilbertSchmidtSq A := by
  rw [hilbertSchmidtNorm_sq, ENNReal.ofReal_toReal hA.ne]

theorem hilbertSchmidtSq_mul_contractions (A L R : H →L[ℂ] H)
    (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1) :
    hilbertSchmidtSq (L * A * R) ≤ hilbertSchmidtSq A := by
  have hb (B : H →L[ℂ] H) (hB : ‖B‖ ≤ 1) :
      ENNReal.ofReal (‖B‖ ^ 2) ≤ 1 := by
    simpa only [one_pow, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hB 2)
  calc
    _ ≤ ENNReal.ofReal (‖R‖ ^ 2) * hilbertSchmidtSq (L * A) :=
      hilbertSchmidtSq_comp_right_le (L * A) R
    _ ≤ 1 * (ENNReal.ofReal (‖L‖ ^ 2) * hilbertSchmidtSq A) :=
      by simpa only [← ContinuousLinearMap.mul_def] using
        mul_le_mul (hb R hR) (hilbertSchmidtSq_comp_le L A) zero_le zero_le
    _ ≤ 1 * (1 * hilbertSchmidtSq A) := by gcongr; exact hb L hL
    _ = _ := by simp only [one_mul]

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace L] in
theorem hilbertSchmidtNorm_comp_left_le {A : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (B : K →L[ℂ] L) :
    hilbertSchmidtNorm (B.comp A) ≤ ‖B‖ * hilbertSchmidtNorm A := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.ne)
    (hilbertSchmidtSq_comp_le B A)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h
  calc
    _ ≤ Real.sqrt (‖B‖ ^ 2 * (hilbertSchmidtSq A).toReal) := Real.sqrt_le_sqrt h
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      rfl

theorem hilbertSchmidtNorm_comp_right_le {A : K →L[ℂ] L}
    (hA : IsHilbertSchmidt A) (B : H →L[ℂ] K) :
    hilbertSchmidtNorm (A.comp B) ≤ ‖B‖ * hilbertSchmidtNorm A := by
  rw [← hilbertSchmidtNorm_adjoint (A.comp B), ContinuousLinearMap.adjoint_comp]
  simpa only [ContinuousLinearMap.adjoint.norm_map, hilbertSchmidtNorm_adjoint] using
    hilbertSchmidtNorm_comp_left_le hA.adjoint B.adjoint

theorem hilbertSchmidt_mul_isTraceClass {A B : H →L[ℂ] H}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) [SeparableSpace H] :
    IsTraceClass (A * B) := by
  simpa only [ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.mul_def] using
    hilbertSchmidt_adjoint_comp_isTraceClass hA.adjoint hB

theorem traceNorm_hilbertSchmidt_mul_le {A B : H →L[ℂ] H}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) [SeparableSpace H] :
    traceNorm (A * B) ≤ hilbertSchmidtNorm A * hilbertSchmidtNorm B := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hilbertSchmidt_adjoint_comp_nuclearNorm_le hA.adjoint hB)
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h
  simpa only [ContinuousLinearMap.adjoint_adjoint, traceNorm, hilbertSchmidtNorm,
    hilbertSchmidtSq_adjoint, ← ContinuousLinearMap.mul_def] using h

def hilbertSchmidtSandwich {A B : H →L[ℂ] H}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) [SeparableSpace H] :
    (H →L[ℂ] H) →L[ℂ] TraceOperator H H := by
  refine LinearMap.mkContinuous
    { toFun U := ⟨A * U * B, hilbertSchmidt_mul_isTraceClass (hA.comp_right U) hB⟩
      map_add' U V := TraceOperator.ext (by
        simp only [TraceOperator.operator_add, mul_add, add_mul])
      map_smul' z U := TraceOperator.ext (by
        simp only [TraceOperator.operator_smul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, RingHom.id_apply]) }
    (hilbertSchmidtNorm A * hilbertSchmidtNorm B) ?_
  intro U
  change traceNorm (A * U * B) ≤ (hilbertSchmidtNorm A * hilbertSchmidtNorm B) * ‖U‖
  calc
    _ ≤ hilbertSchmidtNorm (A * U) * hilbertSchmidtNorm B :=
      traceNorm_hilbertSchmidt_mul_le (hA.comp_right U) hB
    _ ≤ (‖U‖ * hilbertSchmidtNorm A) * hilbertSchmidtNorm B :=
      mul_le_mul_of_nonneg_right (hilbertSchmidtNorm_comp_right_le hA U)
        (hilbertSchmidtNorm_nonneg B)
    _ = _ := by ring

@[simp] theorem hilbertSchmidtSandwich_operator {A B : H →L[ℂ] H}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) [SeparableSpace H]
    (U : H →L[ℂ] H) :
    (hilbertSchmidtSandwich hA hB U).operator = A * U * B := rfl

theorem norm_hilbertSchmidtSandwich_le {A B : H →L[ℂ] H}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) [SeparableSpace H]
    (U : H →L[ℂ] H) :
    ‖hilbertSchmidtSandwich hA hB U‖ ≤
      ‖U‖ * hilbertSchmidtNorm A * hilbertSchmidtNorm B :=
  (traceNorm_hilbertSchmidt_mul_le (hA.comp_right U) hB).trans
    (mul_le_mul_of_nonneg_right (hilbertSchmidtNorm_comp_right_le hA U)
      (hilbertSchmidtNorm_nonneg B))

end HighDimensionalNeumannPolya
