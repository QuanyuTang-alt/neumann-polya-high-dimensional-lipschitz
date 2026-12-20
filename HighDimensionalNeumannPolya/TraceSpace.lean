module

public import HighDimensionalNeumannPolya.NuclearSummation
public import HighDimensionalNeumannPolya.TraceApproximation

/-!
Trace-class operators with their nuclear norm form a normed complex
vector space. The inclusion into bounded operators is a contraction,
and the operator trace is a bounded linear functional.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

def traceNorm (A : H →L[ℂ] K) : ℝ := (nuclearNorm A).toReal

omit [CompleteSpace H] [CompleteSpace K] in
theorem norm_le_traceNorm {A : H →L[ℂ] K} (hA : IsTraceClass A) : ‖A‖ ≤ traceNorm A := by
  have h := ENNReal.toReal_mono hA.nuclearNorm_lt_top.ne (ofReal_norm_le_nuclearNorm A)
  simpa only [traceNorm, ENNReal.toReal_ofReal (norm_nonneg _)] using h

omit [CompleteSpace H] in
theorem traceNorm_add_le {A B : H →L[ℂ] K} (hA : IsTraceClass A) (hB : IsTraceClass B) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hA.nuclearNorm_lt_top.ne, hB.nuclearNorm_lt_top.ne⟩)
    (nuclearNorm_add_le A B)
  simpa only [traceNorm, ENNReal.toReal_add hA.nuclearNorm_lt_top.ne hB.nuclearNorm_lt_top.ne]
    using h

omit [CompleteSpace H] [CompleteSpace K] in
theorem traceNorm_smul_le {A : H →L[ℂ] K} (hA : IsTraceClass A) (z : ℂ) :
    traceNorm (z • A) ≤ ‖z‖ * traceNorm A := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.nuclearNorm_lt_top.ne)
    (nuclearNorm_smul_le hA z)
  simpa only [traceNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] using h

omit [CompleteSpace H] [CompleteSpace K] in
theorem traceNorm_smul {A : H →L[ℂ] K} (hA : IsTraceClass A) (z : ℂ) :
    traceNorm (z • A) = ‖z‖ * traceNorm A := by
  apply le_antisymm (traceNorm_smul_le hA z)
  by_cases hz : z = 0
  · simp only [hz, zero_smul, norm_zero, zero_mul, traceNorm, nuclearNorm_zero,
      ENNReal.toReal_zero, le_refl]
  · have h := mul_le_mul_of_nonneg_left (traceNorm_smul_le (hA.smul z) z⁻¹) (norm_nonneg z)
    simpa only [inv_smul_smul₀ hz, ← mul_assoc, ← norm_mul, mul_inv_cancel₀ hz,
      norm_one, one_mul] using h

omit [CompleteSpace H] [CompleteSpace K] in
@[simp] theorem traceNorm_zero : traceNorm (0 : H →L[ℂ] K) = 0 := by
  simp only [traceNorm, nuclearNorm_zero, ENNReal.toReal_zero]

omit [CompleteSpace H] [CompleteSpace K] in
theorem traceNorm_eq_zero_iff {A : H →L[ℂ] K} (hA : IsTraceClass A) :
    traceNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    exact norm_eq_zero.mp (le_antisymm (h ▸ norm_le_traceNorm hA) (norm_nonneg _))
  · rintro rfl
    exact traceNorm_zero

structure TraceOperator (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  operator : H →L[ℂ] K
  traceClass : IsTraceClass operator

namespace TraceOperator

omit [CompleteSpace H] [CompleteSpace K] in
@[ext] theorem ext {A B : TraceOperator H K} (h : A.operator = B.operator) : A = B := by
  cases A
  cases B
  cases h
  rfl

omit [CompleteSpace H] [CompleteSpace K] in
theorem operator_injective : Function.Injective (operator : TraceOperator H K → H →L[ℂ] K) :=
  fun _ _ => ext

instance : Zero (TraceOperator H K) := ⟨⟨0, isTraceClass_zero⟩⟩
instance : Add (TraceOperator H K) := ⟨fun A B => ⟨A.operator + B.operator, A.traceClass.add B.traceClass⟩⟩
instance : Neg (TraceOperator H K) := ⟨fun A => ⟨-A.operator, A.traceClass.neg⟩⟩
instance : Sub (TraceOperator H K) := ⟨fun A B => ⟨A.operator - B.operator, A.traceClass.sub B.traceClass⟩⟩
instance : SMul ℂ (TraceOperator H K) := ⟨fun z A => ⟨z • A.operator, A.traceClass.smul z⟩⟩
instance : SMul ℕ (TraceOperator H K) := ⟨fun n A =>
  ⟨n • A.operator, by simpa only [Nat.cast_smul_eq_nsmul ℂ] using A.traceClass.smul (n : ℂ)⟩⟩
instance : SMul ℤ (TraceOperator H K) := ⟨fun n A =>
  ⟨n • A.operator, by simpa only [Int.cast_smul_eq_zsmul ℂ] using A.traceClass.smul (n : ℂ)⟩⟩

omit [CompleteSpace H] [CompleteSpace K] in
@[simp] theorem operator_zero : (0 : TraceOperator H K).operator = 0 := rfl
omit [CompleteSpace H] in
@[simp] theorem operator_add (A B : TraceOperator H K) :
    (A + B).operator = A.operator + B.operator := rfl
omit [CompleteSpace H] [CompleteSpace K] in
@[simp] theorem operator_neg (A : TraceOperator H K) : (-A).operator = -A.operator := rfl
omit [CompleteSpace H] in
@[simp] theorem operator_sub (A B : TraceOperator H K) :
    (A - B).operator = A.operator - B.operator := rfl
omit [CompleteSpace H] [CompleteSpace K] in
@[simp] theorem operator_smul (z : ℂ) (A : TraceOperator H K) :
    (z • A).operator = z • A.operator := rfl

instance : AddCommGroup (TraceOperator H K) :=
  operator_injective.addCommGroup operator rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def operatorAddHom : TraceOperator H K →+ (H →L[ℂ] K) where
  toFun := operator
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℂ (TraceOperator H K) :=
  operator_injective.module ℂ operatorAddHom (fun _ _ => rfl)

instance : Norm (TraceOperator H K) := ⟨fun A => traceNorm A.operator⟩

omit [CompleteSpace H] [CompleteSpace K] in
theorem norm_def (A : TraceOperator H K) : ‖A‖ = traceNorm A.operator := rfl

omit [CompleteSpace H] in
theorem normedCore : NormedSpace.Core ℂ (TraceOperator H K) where
  norm_nonneg A := ENNReal.toReal_nonneg
  norm_eq_zero_iff A := by
    rw [norm_def, traceNorm_eq_zero_iff A.traceClass]
    exact ⟨fun h => ext h, fun h => congrArg operator h⟩
  norm_smul z A := traceNorm_smul A.traceClass z
  norm_triangle A B := traceNorm_add_le A.traceClass B.traceClass

instance : NormedAddCommGroup (TraceOperator H K) := .ofCore normedCore
instance : NormedSpace ℂ (TraceOperator H K) := .ofCore normedCore

omit [CompleteSpace H] [CompleteSpace K] in
theorem norm_operator_le (A : TraceOperator H K) : ‖A.operator‖ ≤ ‖A‖ :=
  norm_le_traceNorm A.traceClass

def inclusion : TraceOperator H K →L[ℂ] (H →L[ℂ] K) := by
  refine LinearMap.mkContinuous
    { toFun := operator
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 ?_
  intro A
  change ‖A.operator‖ ≤ 1 * ‖A‖
  simpa only [one_mul] using A.norm_operator_le

omit [CompleteSpace H] in
@[simp] theorem inclusion_apply (A : TraceOperator H K) : inclusion A = A.operator := rfl

def trace : TraceOperator H H →L[ℂ] ℂ := by
  refine LinearMap.mkContinuous
    { toFun A := operatorTrace A.operator
      map_add' A B := operatorTrace_add A.traceClass B.traceClass
      map_smul' z A := by
        change operatorTrace (z • A.operator) = z • operatorTrace A.operator
        simpa only [smul_eq_mul] using operatorTrace_smul A.traceClass z }
    1 ?_
  intro A
  change ‖operatorTrace A.operator‖ ≤ 1 * ‖A‖
  have h := ENNReal.toReal_mono A.traceClass.nuclearNorm_lt_top.ne
    (ofReal_norm_operatorTrace_le_nuclearNorm A.operator)
  simpa only [norm_def, traceNorm, one_mul, ENNReal.toReal_ofReal (norm_nonneg _)] using h

@[simp] theorem trace_apply (A : TraceOperator H H) : trace A = operatorTrace A.operator := rfl

end TraceOperator

end HighDimensionalNeumannPolya
