module

public import HighDimensionalNeumannPolya.OperatorNormTriangles

/-!
Finite words of genuine bounded operators separated by a projection.
Every merge has two commutators in the trace ideal. The recursive
coefficient bounds are independent of the Hilbert space and of the
nonnegative relative mass B.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure ProjectionLetter (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  operator : H →L[ℂ] H
  bound : ℝ≥0
  commutatorBound : ℝ≥0

def projectionFreeProduct : List (ProjectionLetter H) → H →L[ℂ] H
  | [] => 1
  | u :: us => u.operator * projectionFreeProduct us

def projectionWord (P : H →L[ℂ] H) : List (ProjectionLetter H) → H →L[ℂ] H
  | [] => P
  | u :: us => P * u.operator * projectionWord P us

def projectionWordDefect (P : H →L[ℂ] H) (us : List (ProjectionLetter H)) : H →L[ℂ] H :=
  projectionWord P us - P * projectionFreeProduct us * P

def projectionProductBudget : List (ProjectionLetter H) → ℝ
  | [] => 1
  | u :: us => (u.bound : ℝ) * projectionProductBudget us

def projectionCommutatorBudget : List (ProjectionLetter H) → ℝ
  | [] => 0
  | u :: us => (u.bound : ℝ) * projectionCommutatorBudget us +
      (u.commutatorBound : ℝ) * projectionProductBudget us

def projectionTraceBudget : List (ProjectionLetter H) → ℝ
  | [] => 0
  | u :: us => (u.bound : ℝ) * projectionTraceBudget us +
      (u.commutatorBound : ℝ) * projectionCommutatorBudget us

def ProjectionLetterControlled (P : H →L[ℂ] H) (B : ℝ) (u : ProjectionLetter H) : Prop :=
  ‖u.operator‖ ≤ u.bound ∧ IsHilbertSchmidt (u.operator * P - P * u.operator) ∧
    hilbertSchmidtNorm (u.operator * P - P * u.operator) ≤
      (u.commutatorBound : ℝ) * Real.sqrt B

theorem projectionProductBudget_nonneg (us : List (ProjectionLetter H)) :
    0 ≤ projectionProductBudget us := by
  induction us with
  | nil => exact zero_le_one
  | cons u us ih => exact mul_nonneg u.bound.coe_nonneg ih

theorem projectionCommutatorBudget_nonneg (us : List (ProjectionLetter H)) :
    0 ≤ projectionCommutatorBudget us := by
  induction us with
  | nil => exact le_rfl
  | cons u us ih =>
    exact add_nonneg (mul_nonneg u.bound.coe_nonneg ih)
      (mul_nonneg u.commutatorBound.coe_nonneg (projectionProductBudget_nonneg us))

theorem projectionTraceBudget_nonneg (us : List (ProjectionLetter H)) :
    0 ≤ projectionTraceBudget us := by
  induction us with
  | nil => exact le_rfl
  | cons u us ih =>
    exact add_nonneg (mul_nonneg u.bound.coe_nonneg ih)
      (mul_nonneg u.commutatorBound.coe_nonneg (projectionCommutatorBudget_nonneg us))

theorem projectionFreeProduct_norm_le (P : H →L[ℂ] H) (B : ℝ)
    (us : List (ProjectionLetter H))
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B u) :
    ‖projectionFreeProduct us‖ ≤ projectionProductBudget us := by
  induction us with
  | nil =>
    change ‖(1 : H →L[ℂ] H)‖ ≤ 1
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (by intro x; change ‖x‖ ≤ 1 * ‖x‖; rw [one_mul])
  | cons u us ih =>
    apply (norm_mul_le _ _).trans
    exact mul_le_mul (hc u (by simp)).1 (ih (fun v hv => hc v (by simp [hv])))
      (norm_nonneg _) u.bound.coe_nonneg

theorem projectionWordDefect_nil (P : H →L[ℂ] H) (hP : P * P = P) :
    projectionWordDefect P [] = 0 := by
  simp only [projectionWordDefect, projectionWord, projectionFreeProduct, mul_one, hP, sub_self]

theorem projectionWordDefect_cons (P : H →L[ℂ] H) (u : ProjectionLetter H)
    (us : List (ProjectionLetter H)) :
    projectionWordDefect P (u :: us) =
      P * u.operator * projectionWordDefect P us -
        crossChannelProduct P u.operator (projectionFreeProduct us) := by
  dsimp only [projectionWordDefect, projectionWord, projectionFreeProduct, crossChannelProduct]
  noncomm_ring

theorem projection_product_commutator (P A C : H →L[ℂ] H) :
    A * C * P - P * (A * C) =
      A * (C * P - P * C) + (A * P - P * A) * C := by
  noncomm_ring

theorem projection_left_leak (P A : H →L[ℂ] H) (hP : P * P = P) :
    P * A * (1 - P) = -(P * (A * P - P * A)) := by
  have hPP (X : H →L[ℂ] H) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
  noncomm_ring
  simp only [hPP]
  abel

theorem projection_right_leak (P A : H →L[ℂ] H) (hP : P * P = P) :
    (1 - P) * A * P = (A * P - P * A) * P := by
  noncomm_ring
  simp only [hP]
  abel

variable [CompleteSpace H]

theorem crossChannelProduct_isHilbertSchmidt_left {P A C : H →L[ℂ] H}
    (hP : P * P = P) (hA : IsHilbertSchmidt (A * P - P * A)) :
    IsHilbertSchmidt (crossChannelProduct P A C) := by
  rw [crossChannelProduct, projection_left_leak P A hP]
  exact (((hA.comp_left P).neg.comp_right C).comp_right P)

theorem crossChannelProduct_hilbertSchmidtNorm_left_le {P A C : H →L[ℂ] H}
    (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    (hA : IsHilbertSchmidt (A * P - P * A)) :
    hilbertSchmidtNorm (crossChannelProduct P A C) ≤
      ‖C‖ * hilbertSchmidtNorm (A * P - P * A) := by
  rw [crossChannelProduct, projection_left_leak P A hP]
  apply (hilbertSchmidtNorm_mul_contraction_right
    (((hA.comp_left P).neg).comp_right C) hnP).trans
  apply (hilbertSchmidtNorm_comp_right_le (hA.comp_left P).neg C).trans
  rw [hilbertSchmidtNorm_neg]
  exact mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_mul_contraction_left hA hnP)
    (norm_nonneg C)

variable [SeparableSpace H]

theorem projectionWord_estimates (P : H →L[ℂ] H) (hP : P * P = P)
    (hnP : ‖P‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B) (us : List (ProjectionLetter H))
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B u) :
    IsHilbertSchmidt (projectionFreeProduct us * P - P * projectionFreeProduct us) ∧
      hilbertSchmidtNorm (projectionFreeProduct us * P - P * projectionFreeProduct us) ≤
        projectionCommutatorBudget us * Real.sqrt B ∧
      IsHilbertSchmidt (projectionWordDefect P us) ∧
      hilbertSchmidtNorm (projectionWordDefect P us) ≤
        projectionCommutatorBudget us * Real.sqrt B ∧
      IsTraceClass (projectionWordDefect P us) ∧
      traceNorm (projectionWordDefect P us) ≤ projectionTraceBudget us * B := by
  induction us with
  | nil =>
    simp only [projectionFreeProduct, one_mul, mul_one, sub_self,
      projectionWordDefect_nil P hP, projectionCommutatorBudget, projectionTraceBudget,
      zero_mul, traceNorm_zero, hilbertSchmidtNorm, hilbertSchmidtSq_zero,
      ENNReal.toReal_zero, Real.sqrt_zero]
    exact ⟨isHilbertSchmidt_zero, le_rfl, isHilbertSchmidt_zero, le_rfl,
      isTraceClass_zero, le_rfl⟩
  | cons u us ih =>
    have hu := hc u (by simp)
    have htail : ∀ v ∈ us, ProjectionLetterControlled P B v := fun v hv => hc v (by simp [hv])
    obtain ⟨htc, htn, hdh, hdhn, hdt, hdtn⟩ := ih htail
    have hprod := projectionFreeProduct_norm_le P B us htail
    have hPu : ‖P * u.operator‖ ≤ u.bound := by
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hnP
        (norm_nonneg _)).trans (by simpa only [one_mul] using hu.1))
    have hcL : IsHilbertSchmidt
        (u.operator * (projectionFreeProduct us * P - P * projectionFreeProduct us)) :=
      htc.comp_left u.operator
    have hcR : IsHilbertSchmidt
        ((u.operator * P - P * u.operator) * projectionFreeProduct us) :=
      hu.2.1.comp_right (projectionFreeProduct us)
    have hcomm : IsHilbertSchmidt
        (projectionFreeProduct (u :: us) * P - P * projectionFreeProduct (u :: us)) := by
      rw [projectionFreeProduct, projection_product_commutator]
      exact hcL.add hcR
    have hcommNorm : hilbertSchmidtNorm
        (projectionFreeProduct (u :: us) * P - P * projectionFreeProduct (u :: us)) ≤
          projectionCommutatorBudget (u :: us) * Real.sqrt B := by
      rw [projectionFreeProduct, projection_product_commutator]
      apply (hilbertSchmidtNorm_add_le hcL hcR).trans
      calc
        _ ≤ ‖u.operator‖ *
              hilbertSchmidtNorm (projectionFreeProduct us * P - P * projectionFreeProduct us) +
            ‖projectionFreeProduct us‖ *
              hilbertSchmidtNorm (u.operator * P - P * u.operator) :=
          add_le_add (hilbertSchmidtNorm_comp_left_le htc u.operator)
            (hilbertSchmidtNorm_comp_right_le hu.2.1 (projectionFreeProduct us))
        _ ≤ (u.bound : ℝ) * (projectionCommutatorBudget us * Real.sqrt B) +
            projectionProductBudget us * ((u.commutatorBound : ℝ) * Real.sqrt B) :=
          add_le_add (mul_le_mul hu.1 htn (hilbertSchmidtNorm_nonneg _) u.bound.coe_nonneg)
            (mul_le_mul hprod hu.2.2 (hilbertSchmidtNorm_nonneg _)
              (projectionProductBudget_nonneg us))
        _ = _ := by dsimp only [projectionCommutatorBudget]; ring
    have hcrossH := crossChannelProduct_isHilbertSchmidt_left hP hu.2.1 (C := projectionFreeProduct us)
    have hcrossT := crossChannelProduct_isTraceClass hP hu.2.1 htc
    have hdefH : IsHilbertSchmidt (projectionWordDefect P (u :: us)) := by
      rw [projectionWordDefect_cons]
      exact (hdh.comp_left (P * u.operator)).sub hcrossH
    have hdefT : IsTraceClass (projectionWordDefect P (u :: us)) := by
      rw [projectionWordDefect_cons]
      exact (hdt.comp_left (P * u.operator)).sub hcrossT
    refine ⟨hcomm, hcommNorm, hdefH, ?_, hdefT, ?_⟩
    · rw [projectionWordDefect_cons]
      apply (hilbertSchmidtNorm_sub_le (hdh.comp_left (P * u.operator)) hcrossH).trans
      calc
        _ ≤ ‖P * u.operator‖ * hilbertSchmidtNorm (projectionWordDefect P us) +
            ‖projectionFreeProduct us‖ * hilbertSchmidtNorm (u.operator * P - P * u.operator) :=
          add_le_add (hilbertSchmidtNorm_comp_left_le hdh (P * u.operator))
            (crossChannelProduct_hilbertSchmidtNorm_left_le hP hnP hu.2.1)
        _ ≤ (u.bound : ℝ) * (projectionCommutatorBudget us * Real.sqrt B) +
            projectionProductBudget us * ((u.commutatorBound : ℝ) * Real.sqrt B) :=
          add_le_add (mul_le_mul hPu hdhn (hilbertSchmidtNorm_nonneg _) u.bound.coe_nonneg)
            (mul_le_mul hprod hu.2.2 (hilbertSchmidtNorm_nonneg _)
              (projectionProductBudget_nonneg us))
        _ = _ := by dsimp only [projectionCommutatorBudget]; ring
    · rw [projectionWordDefect_cons]
      apply (traceNorm_sub_le (hdt.comp_left (P * u.operator)) hcrossT).trans
      calc
        _ ≤ ‖P * u.operator‖ * traceNorm (projectionWordDefect P us) +
            hilbertSchmidtNorm (u.operator * P - P * u.operator) *
              hilbertSchmidtNorm (projectionFreeProduct us * P - P * projectionFreeProduct us) :=
          add_le_add (traceNorm_comp_left_le hdt (P * u.operator))
            (crossChannelProduct_traceNorm_le hP hnP hu.2.1 htc)
        _ ≤ (u.bound : ℝ) * (projectionTraceBudget us * B) +
            ((u.commutatorBound : ℝ) * Real.sqrt B) *
              (projectionCommutatorBudget us * Real.sqrt B) :=
          add_le_add (mul_le_mul hPu hdtn ENNReal.toReal_nonneg u.bound.coe_nonneg)
            (mul_le_mul hu.2.2 htn (hilbertSchmidtNorm_nonneg _)
              (mul_nonneg u.commutatorBound.coe_nonneg (Real.sqrt_nonneg _)))
        _ = _ := by
          dsimp only [projectionTraceBudget]
          calc
            _ = (u.bound : ℝ) * projectionTraceBudget us * B +
                (u.commutatorBound : ℝ) * projectionCommutatorBudget us *
                  Real.sqrt B ^ 2 := by ring
            _ = _ := by rw [Real.sq_sqrt hB]; ring

theorem projectionWord_relativeTrace (P : H →L[ℂ] H) (hP : P * P = P)
    (hnP : ‖P‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B) (us : List (ProjectionLetter H))
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B u)
    (hfree : IsTraceClass (P * projectionFreeProduct us * P)) :
    IsTraceClass (projectionWord P us) ∧
      ‖operatorTrace (projectionWord P us) -
        operatorTrace (P * projectionFreeProduct us * P)‖ ≤ projectionTraceBudget us * B := by
  have h := projectionWord_estimates P hP hnP hB us hc
  have he : projectionWord P us =
      projectionWordDefect P us + P * projectionFreeProduct us * P := by
    simp only [projectionWordDefect, sub_add_cancel]
  refine ⟨he ▸ h.2.2.2.2.1.add hfree, ?_⟩
  rw [he, operatorTrace_add h.2.2.2.2.1 hfree, add_sub_cancel_right]
  exact (norm_operatorTrace_le_traceNorm h.2.2.2.2.1).trans h.2.2.2.2.2

theorem projectionWord_reduction (P : H →L[ℂ] H) (hP : P * P = P)
    (hnP : ‖P‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B) (us : List (ProjectionLetter H))
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B u) :
    IsHilbertSchmidt (projectionWord P us - projectionFreeProduct us * P) ∧
      IsHilbertSchmidt (projectionWord P us - P * projectionFreeProduct us) ∧
        hilbertSchmidtNorm (projectionWord P us - projectionFreeProduct us * P) +
          hilbertSchmidtNorm (projectionWord P us - P * projectionFreeProduct us) ≤
            4 * projectionCommutatorBudget us * Real.sqrt B := by
  obtain ⟨hcomm, hcn, hdef, hdn, _, _⟩ := projectionWord_estimates P hP hnP hB us hc
  have hright : projectionWord P us - projectionFreeProduct us * P =
      projectionWordDefect P us -
        (projectionFreeProduct us * P - P * projectionFreeProduct us) * P := by
    dsimp only [projectionWordDefect]
    noncomm_ring
    simp only [hP]
  have hleft : projectionWord P us - P * projectionFreeProduct us =
      projectionWordDefect P us +
        P * (projectionFreeProduct us * P - P * projectionFreeProduct us) := by
    have hPP (X : H →L[ℂ] H) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
    dsimp only [projectionWordDefect]
    noncomm_ring
    simp only [hPP]
  refine ⟨hright ▸ hdef.sub (hcomm.comp_right P),
    hleft ▸ hdef.add (hcomm.comp_left P), ?_⟩
  rw [hright, hleft]
  have hr := (hilbertSchmidtNorm_sub_le hdef (hcomm.comp_right P)).trans
    (add_le_add hdn ((hilbertSchmidtNorm_mul_contraction_right hcomm hnP).trans hcn))
  have hl := (hilbertSchmidtNorm_add_le hdef (hcomm.comp_left P)).trans
    (add_le_add hdn ((hilbertSchmidtNorm_mul_contraction_left hcomm hnP).trans hcn))
  simp only [← ContinuousLinearMap.mul_def] at hr hl
  linarith only [hr, hl]

end HighDimensionalNeumannPolya
