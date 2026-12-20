module

public import HighDimensionalNeumannPolya.MixedProjectionTrace

/-!
Literal finite paths of bounded multipliers and an idempotent contraction.
Removing every projection gives the free product. If a projection occurs,
the actual path differs from the left-projected free product by a genuine
Hilbert--Schmidt operator, with a recursively computed commutator bound.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

inductive ProjectionPathFactor (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  | letter (u : ProjectionLetter H)
  | projection

def projectionPathWord (P : H →L[ℂ] H) :
    List (ProjectionPathFactor H) → H →L[ℂ] H
  | [] => 1
  | .letter u :: us => u.operator * projectionPathWord P us
  | .projection :: us => P * projectionPathWord P us

def projectionPathFreeProduct : List (ProjectionPathFactor H) → H →L[ℂ] H
  | [] => 1
  | .letter u :: us => u.operator * projectionPathFreeProduct us
  | .projection :: us => projectionPathFreeProduct us

def projectionPathHasProjection : List (ProjectionPathFactor H) → Bool
  | [] => false
  | .letter _ :: us => projectionPathHasProjection us
  | .projection :: _ => true

def projectionPathProductBudget : List (ProjectionPathFactor H) → ℝ
  | [] => 1
  | .letter u :: us => (u.bound : ℝ) * projectionPathProductBudget us
  | .projection :: us => projectionPathProductBudget us

def projectionPathCommutatorBudget : List (ProjectionPathFactor H) → ℝ
  | [] => 0
  | .letter u :: us =>
      (u.bound : ℝ) * projectionPathCommutatorBudget us +
        (u.commutatorBound : ℝ) * projectionPathProductBudget us
  | .projection :: us => projectionPathCommutatorBudget us

def ProjectionPathControlled (P : H →L[ℂ] H) (B : ℝ) :
    ProjectionPathFactor H → Prop
  | .letter u => ProjectionLetterControlled P B u
  | .projection => True

theorem projectionPathProductBudget_nonneg (us : List (ProjectionPathFactor H)) :
    0 ≤ projectionPathProductBudget us := by
  induction us with
  | nil => exact zero_le_one
  | cons u us ih =>
    cases u with
    | letter u => exact mul_nonneg u.bound.coe_nonneg ih
    | projection => exact ih

theorem projectionPathCommutatorBudget_nonneg (us : List (ProjectionPathFactor H)) :
    0 ≤ projectionPathCommutatorBudget us := by
  induction us with
  | nil => exact le_rfl
  | cons u us ih =>
    cases u with
    | letter u =>
      exact add_nonneg (mul_nonneg u.bound.coe_nonneg ih)
        (mul_nonneg u.commutatorBound.coe_nonneg (projectionPathProductBudget_nonneg us))
    | projection => exact ih

theorem projectionPathFreeProduct_norm_le (P : H →L[ℂ] H) (B : ℝ)
    (us : List (ProjectionPathFactor H))
    (hc : ∀ u ∈ us, ProjectionPathControlled P B u) :
    ‖projectionPathFreeProduct us‖ ≤ projectionPathProductBudget us := by
  induction us with
  | nil =>
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (by intro x; change ‖x‖ ≤ 1 * ‖x‖; rw [one_mul])
  | cons u us ih =>
    have ht := ih (fun v hv => hc v (by simp only [List.mem_cons, hv, or_true]))
    cases u with
    | letter u =>
      have hu : ProjectionLetterControlled P B u := hc (.letter u) (by simp only [List.mem_cons, true_or])
      exact (norm_mul_le _ _).trans
        (mul_le_mul hu.1 ht (norm_nonneg _) u.bound.coe_nonneg)
    | projection => exact ht

theorem projectionPathWord_norm_le (P : H →L[ℂ] H) (hnP : ‖P‖ ≤ 1) (B : ℝ)
    (us : List (ProjectionPathFactor H))
    (hc : ∀ u ∈ us, ProjectionPathControlled P B u) :
    ‖projectionPathWord P us‖ ≤ projectionPathProductBudget us := by
  induction us with
  | nil =>
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (by intro x; change ‖x‖ ≤ 1 * ‖x‖; rw [one_mul])
  | cons u us ih =>
    have ht := ih (fun v hv => hc v (by simp only [List.mem_cons, hv, or_true]))
    cases u with
    | letter u =>
      have hu : ProjectionLetterControlled P B u := hc (.letter u) (by simp only [List.mem_cons, true_or])
      exact (norm_mul_le _ _).trans
        (mul_le_mul hu.1 ht (norm_nonneg _) u.bound.coe_nonneg)
    | projection =>
      exact (norm_mul_le _ _).trans ((mul_le_mul hnP ht (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))

theorem projectionPathWord_eq_free (P : H →L[ℂ] H) (us : List (ProjectionPathFactor H))
    (hn : projectionPathHasProjection us = false) :
    projectionPathWord P us = projectionPathFreeProduct us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | letter u =>
      exact congrArg (fun X => u.operator * X) (ih hn)
    | projection => contradiction

def projectionPathDefect (P : H →L[ℂ] H) (us : List (ProjectionPathFactor H)) :
    H →L[ℂ] H :=
  projectionPathWord P us - P * projectionPathFreeProduct us

theorem projectionPathDefect_letter (P : H →L[ℂ] H) (u : ProjectionLetter H)
    (us : List (ProjectionPathFactor H)) :
    projectionPathDefect P (.letter u :: us) =
      u.operator * projectionPathDefect P us +
        (u.operator * P - P * u.operator) * projectionPathFreeProduct us := by
  dsimp only [projectionPathDefect, projectionPathWord, projectionPathFreeProduct]
  noncomm_ring

theorem projectionPathDefect_projection (P : H →L[ℂ] H) (hP : P * P = P)
    (us : List (ProjectionPathFactor H)) :
    projectionPathDefect P (.projection :: us) = P * projectionPathDefect P us := by
  dsimp only [projectionPathDefect, projectionPathWord, projectionPathFreeProduct]
  rw [mul_sub, ← mul_assoc P P, hP]

theorem projectionPathDefect_projection_free (P : H →L[ℂ] H)
    (us : List (ProjectionPathFactor H)) (hn : projectionPathHasProjection us = false) :
    projectionPathDefect P (.projection :: us) = 0 := by
  dsimp only [projectionPathDefect, projectionPathWord, projectionPathFreeProduct]
  rw [projectionPathWord_eq_free P us hn, sub_self]

variable [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
theorem projectionPathDefect_estimates (P : H →L[ℂ] H) (hP : P * P = P)
    (hnP : ‖P‖ ≤ 1) {B : ℝ} (us : List (ProjectionPathFactor H))
    (hc : ∀ u ∈ us, ProjectionPathControlled P B u)
    (hp : projectionPathHasProjection us = true) :
    IsHilbertSchmidt (projectionPathDefect P us) ∧
      hilbertSchmidtNorm (projectionPathDefect P us) ≤
        projectionPathCommutatorBudget us * Real.sqrt B := by
  induction us with
  | nil => contradiction
  | cons u us ih =>
    have ht : ∀ v ∈ us, ProjectionPathControlled P B v :=
      fun v hv => hc v (by simp only [List.mem_cons, hv, or_true])
    cases u with
    | letter u =>
      have hu : ProjectionLetterControlled P B u := hc (.letter u) (by simp only [List.mem_cons, true_or])
      obtain ⟨hd, hdn⟩ := ih ht hp
      have hL := hd.comp_left u.operator
      have hR := hu.2.1.comp_right (projectionPathFreeProduct us)
      rw [projectionPathDefect_letter]
      refine ⟨hL.add hR, (hilbertSchmidtNorm_add_le hL hR).trans ?_⟩
      calc
        _ ≤ ‖u.operator‖ * hilbertSchmidtNorm (projectionPathDefect P us) +
            ‖projectionPathFreeProduct us‖ * hilbertSchmidtNorm (u.operator * P - P * u.operator) :=
          add_le_add (hilbertSchmidtNorm_comp_left_le hd u.operator)
            (hilbertSchmidtNorm_comp_right_le hu.2.1 (projectionPathFreeProduct us))
        _ ≤ (u.bound : ℝ) * (projectionPathCommutatorBudget us * Real.sqrt B) +
            projectionPathProductBudget us * ((u.commutatorBound : ℝ) * Real.sqrt B) :=
          add_le_add (mul_le_mul hu.1 hdn (hilbertSchmidtNorm_nonneg _) u.bound.coe_nonneg)
            (mul_le_mul (projectionPathFreeProduct_norm_le P B us ht) hu.2.2
              (hilbertSchmidtNorm_nonneg _) (projectionPathProductBudget_nonneg us))
        _ = _ := by dsimp only [projectionPathCommutatorBudget]; ring
    | projection =>
      cases htP : projectionPathHasProjection us with
      | false =>
        rw [projectionPathDefect_projection_free P us htP]
        refine ⟨isHilbertSchmidt_zero, ?_⟩
        change hilbertSchmidtNorm (0 : H →L[ℂ] H) ≤
          projectionPathCommutatorBudget us * Real.sqrt B
        simp only [hilbertSchmidtNorm, hilbertSchmidtSq_zero, ENNReal.toReal_zero, Real.sqrt_zero]
        exact mul_nonneg (projectionPathCommutatorBudget_nonneg us) (Real.sqrt_nonneg _)
      | true =>
        obtain ⟨hd, hdn⟩ := ih ht htP
        rw [projectionPathDefect_projection P hP]
        exact ⟨hd.comp_left P, (hilbertSchmidtNorm_mul_contraction_left hd hnP).trans hdn⟩

theorem onePositionFactor_projectionPath_trace_le
    (P : H →L[ℂ] H) (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    {B s K : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s)
    (us : List (ProjectionPathFactor H))
    (hc : ∀ u ∈ us, ProjectionPathControlled P B u)
    (hp : projectionPathHasProjection us = true)
    {S : H →L[ℂ] H} (hS : IsHilbertSchmidt S)
    (hnS : hilbertSchmidtNorm S ≤ s * Real.sqrt B)
    (hsingle : IsTraceClass (S * (P * projectionPathFreeProduct us)))
    (htrace : ‖operatorTrace (S * (P * projectionPathFreeProduct us))‖ ≤ K * B) :
    IsTraceClass (S * projectionPathWord P us) ∧
      ‖operatorTrace (S * projectionPathWord P us)‖ ≤
        (s * projectionPathCommutatorBudget us + K) * B := by
  obtain ⟨hd, hdn⟩ := projectionPathDefect_estimates P hP hnP us hc hp
  have hpair := hilbertSchmidt_mul_isTraceClass hS hd
  have he : S * projectionPathWord P us =
      S * projectionPathDefect P us + S * (P * projectionPathFreeProduct us) := by
    dsimp only [projectionPathDefect]
    noncomm_ring
  refine ⟨he ▸ hpair.add hsingle, ?_⟩
  rw [he, operatorTrace_add hpair hsingle]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_operatorTrace_le_traceNorm hpair).trans
    (traceNorm_hilbertSchmidt_mul_le hS hd)) htrace).trans
  have hn := mul_le_mul hnS hdn (hilbertSchmidtNorm_nonneg _)
    (mul_nonneg hs (Real.sqrt_nonneg _))
  apply (add_le_add hn (le_refl (K * B))).trans_eq
  calc
    _ = s * projectionPathCommutatorBudget us * Real.sqrt B ^ 2 + K * B := by ring
    _ = _ := by rw [Real.sq_sqrt hB]; ring

theorem onePositionFactor_projectionPath_mergedTrace_le
    (P : H →L[ℂ] H) (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    {B s K : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (us : List (ProjectionPathFactor H))
    (hc : ∀ u ∈ us, ProjectionPathControlled P B u)
    {S S' : H →L[ℂ] H} (hclass : IsTraceClass S) (hS : IsHilbertSchmidt S)
    (hnS : hilbertSchmidtNorm S ≤ s * Real.sqrt B)
    (hmerge : projectionPathFreeProduct us * S = S')
    (hzero : operatorTrace S' = 0)
    (htrace : ‖operatorTrace (P * S')‖ ≤ K * B) :
    IsTraceClass (S * projectionPathWord P us) ∧
      ‖operatorTrace (S * projectionPathWord P us)‖ ≤
        (s * projectionPathCommutatorBudget us + K) * B := by
  refine ⟨hclass.comp_right _, ?_⟩
  cases hp : projectionPathHasProjection us with
  | false =>
    rw [projectionPathWord_eq_free P us hp]
    have he := operatorTrace_cyclic hclass (projectionPathFreeProduct us)
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hmerge, hzero] at he
    rw [← he, norm_zero]
    exact mul_nonneg (add_nonneg (mul_nonneg hs (projectionPathCommutatorBudget_nonneg us)) hK) hB
  | true =>
    have he : operatorTrace (S * (P * projectionPathFreeProduct us)) =
        operatorTrace (P * S') := by
      have he₁ := operatorTrace_cyclic (hclass.comp_right P) (projectionPathFreeProduct us)
      have he₂ := operatorTrace_cyclic (hclass.comp_left (projectionPathFreeProduct us)) P
      calc
        _ = operatorTrace (projectionPathFreeProduct us * (S * P)) := by
          simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using he₁.symm
        _ = operatorTrace (P * (projectionPathFreeProduct us * S)) := by
          simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using he₂.symm
        _ = _ := by rw [hmerge]
    exact (onePositionFactor_projectionPath_trace_le P hP hnP hB hs us hc hp hS hnS
      (hclass.comp_right _) (he.symm ▸ htrace)).2

end HighDimensionalNeumannPolya
