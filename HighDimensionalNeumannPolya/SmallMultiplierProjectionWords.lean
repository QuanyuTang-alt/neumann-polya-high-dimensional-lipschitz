module

public import HighDimensionalNeumannPolya.PrefixMixedTrace

/-!
A genuinely small multiplier retains its small factor through every
projection merge. All prefix estimates follow from the original
multiplier bounds and the ordinary letter controls.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def smallPrefixTraceBudget (b C : ℝ) : List (ProjectionLetter H) → ℝ
  | [] => 0
  | u :: us => C * u.commutatorBound * projectionProductBudget us +
      smallPrefixTraceBudget (b * u.bound) (b * u.commutatorBound + C * u.bound) us

def smallPrefixHilbertSchmidtBudget (b C : ℝ) : List (ProjectionLetter H) → ℝ
  | [] => 0
  | u :: us => C * u.bound * projectionProductBudget us +
      smallPrefixHilbertSchmidtBudget (b * u.bound) (b * u.commutatorBound + C * u.bound) us

theorem smallPrefixTraceBudget_nonneg {b C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C)
    (us : List (ProjectionLetter H)) : 0 ≤ smallPrefixTraceBudget b C us := by
  induction us generalizing b C with
  | nil => exact le_rfl
  | cons u us ih =>
    exact add_nonneg (mul_nonneg (mul_nonneg hC u.commutatorBound.coe_nonneg)
      (projectionProductBudget_nonneg us))
      (ih (mul_nonneg hb u.bound.coe_nonneg)
        (add_nonneg (mul_nonneg hb u.commutatorBound.coe_nonneg)
          (mul_nonneg hC u.bound.coe_nonneg)))

theorem smallPrefixHilbertSchmidtBudget_nonneg {b C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C)
    (us : List (ProjectionLetter H)) : 0 ≤ smallPrefixHilbertSchmidtBudget b C us := by
  induction us generalizing b C with
  | nil => exact le_rfl
  | cons u us ih =>
    exact add_nonneg (mul_nonneg (mul_nonneg hC u.bound.coe_nonneg)
      (projectionProductBudget_nonneg us))
      (ih (mul_nonneg hb u.bound.coe_nonneg)
        (add_nonneg (mul_nonneg hb u.commutatorBound.coe_nonneg)
          (mul_nonneg hC u.bound.coe_nonneg)))

variable [CompleteSpace H]

theorem smallMultiplier_mul_controls (P M A : H →L[ℂ] H)
    {B η b C a D : ℝ} (hη : 0 ≤ η) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hnM : ‖M‖ ≤ η * b)
    (hM : IsHilbertSchmidt (M * P - P * M))
    (hcM : hilbertSchmidtNorm (M * P - P * M) ≤ η * C * Real.sqrt B)
    (hnA : ‖A‖ ≤ a) (hA : IsHilbertSchmidt (A * P - P * A))
    (hcA : hilbertSchmidtNorm (A * P - P * A) ≤ D * Real.sqrt B) :
    ‖M * A‖ ≤ η * (b * a) ∧
      IsHilbertSchmidt (M * A * P - P * (M * A)) ∧
        hilbertSchmidtNorm (M * A * P - P * (M * A)) ≤
          η * (b * D + C * a) * Real.sqrt B := by
  have h₁ := hA.comp_left M
  have h₂ := hM.comp_right A
  refine ⟨((norm_mul_le M A).trans
    (mul_le_mul hnM hnA (norm_nonneg _) (mul_nonneg hη hb))).trans_eq (by ring),
    projection_product_commutator P M A ▸ h₁.add h₂, ?_⟩
  rw [projection_product_commutator]
  apply (hilbertSchmidtNorm_add_le h₁ h₂).trans
  exact (add_le_add
    ((hilbertSchmidtNorm_comp_left_le hA M).trans
      (mul_le_mul hnM hcA (hilbertSchmidtNorm_nonneg _) (mul_nonneg hη hb)))
    ((hilbertSchmidtNorm_comp_right_le hM A).trans
      (mul_le_mul hnA hcM (hilbertSchmidtNorm_nonneg _) ha))).trans_eq (by ring)

variable [SeparableSpace H]

theorem smallMultiplier_projectionPrefixDefect_estimates
    (P : H →L[ℂ] H) (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    {B η b C : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (M : H →L[ℂ] H) (hnM : ‖M‖ ≤ η * b)
    (hM : IsHilbertSchmidt (M * P - P * M))
    (hcM : hilbertSchmidtNorm (M * P - P * M) ≤ η * C * Real.sqrt B)
    (us : List (ProjectionLetter H))
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B u) :
    IsHilbertSchmidt (projectionPrefixDefect P M us) ∧
      hilbertSchmidtNorm (projectionPrefixDefect P M us) ≤
        η * smallPrefixHilbertSchmidtBudget b C us * Real.sqrt B ∧
      IsTraceClass (projectionPrefixDefect P M us) ∧
        traceNorm (projectionPrefixDefect P M us) ≤
          η * smallPrefixTraceBudget b C us * B := by
  induction us generalizing M b C with
  | nil =>
    simp only [projectionPrefixDefect_nil, smallPrefixHilbertSchmidtBudget,
      smallPrefixTraceBudget, mul_zero, zero_mul, traceNorm_zero, hilbertSchmidtNorm,
      hilbertSchmidtSq_zero, ENNReal.toReal_zero, Real.sqrt_zero]
    exact ⟨isHilbertSchmidt_zero, le_rfl, isTraceClass_zero, le_rfl⟩
  | cons u us ih =>
    have hu := hc u List.mem_cons_self
    have ht : ∀ v ∈ us, ProjectionLetterControlled P B v :=
      fun v hv => hc v (List.mem_cons_of_mem u hv)
    have hprod := smallMultiplier_mul_controls P M u.operator hη hb
      u.bound.coe_nonneg hnM hM hcM hu.1 hu.2.1 hu.2.2
    have hb' := mul_nonneg hb u.bound.coe_nonneg
    have hC' := add_nonneg (mul_nonneg hb u.commutatorBound.coe_nonneg)
      (mul_nonneg hC u.bound.coe_nonneg)
    obtain ⟨hdh, hdhn, hdt, hdtn⟩ := ih hb' hC' (M * u.operator)
      hprod.1 hprod.2.1 hprod.2.2 ht
    have hxH := crossChannelProduct_isHilbertSchmidt_left hP hM (C := u.operator)
    have hxT := crossChannelProduct_isTraceClass hP hM hu.2.1
    have hy := projectionWord_norm_le P hnP us ht
    have hxhn : hilbertSchmidtNorm
        (crossChannelProduct P M u.operator * projectionWord P us) ≤
          η * C * u.bound * projectionProductBudget us * Real.sqrt B := by
      apply (hilbertSchmidtNorm_comp_right_le hxH _).trans
      exact (mul_le_mul hy
        ((crossChannelProduct_hilbertSchmidtNorm_left_le hP hnP hM).trans
          (mul_le_mul hu.1 hcM (hilbertSchmidtNorm_nonneg _) u.bound.coe_nonneg))
        (hilbertSchmidtNorm_nonneg _) (projectionProductBudget_nonneg us)).trans_eq
          (by ring)
    have hxtn : traceNorm
        (crossChannelProduct P M u.operator * projectionWord P us) ≤
          η * C * u.commutatorBound * projectionProductBudget us * B := by
      apply (traceNorm_comp_right_le hxT _).trans
      apply (mul_le_mul hy
        ((crossChannelProduct_traceNorm_le hP hnP hM hu.2.1).trans
          (mul_le_mul hcM hu.2.2 (hilbertSchmidtNorm_nonneg _)
            (mul_nonneg (mul_nonneg hη hC) (Real.sqrt_nonneg _))))
        ENNReal.toReal_nonneg (projectionProductBudget_nonneg us)).trans_eq
      calc
        _ = η * C * u.commutatorBound * projectionProductBudget us *
            Real.sqrt B ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hB]
    rw [projectionPrefixDefect_cons P M hP]
    refine ⟨hdh.sub (hxH.comp_right _), ?_, hdt.sub (hxT.comp_right _), ?_⟩
    · exact ((hilbertSchmidtNorm_sub_le hdh (hxH.comp_right _)).trans
        (add_le_add hdhn hxhn)).trans_eq
        (by dsimp only [smallPrefixHilbertSchmidtBudget]; ring)
    · exact ((traceNorm_sub_le hdt (hxT.comp_right _)).trans
        (add_le_add hdtn hxtn)).trans_eq
        (by dsimp only [smallPrefixTraceBudget]; ring)

theorem smallMultiplier_projectionWord_relativeTrace
    (P : H →L[ℂ] H) (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    {B η b C : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (M : H →L[ℂ] H) (hnM : ‖M‖ ≤ η * b)
    (hM : IsHilbertSchmidt (M * P - P * M))
    (hcM : hilbertSchmidtNorm (M * P - P * M) ≤ η * C * Real.sqrt B)
    (us : List (ProjectionLetter H))
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B u)
    (hfree : IsTraceClass (P * (M * projectionFreeProduct us) * P)) :
    IsTraceClass (P * M * projectionWord P us) ∧
      ‖operatorTrace (P * M * projectionWord P us) -
        operatorTrace (P * (M * projectionFreeProduct us) * P)‖ ≤
          η * smallPrefixTraceBudget b C us * B := by
  have h := smallMultiplier_projectionPrefixDefect_estimates P hP hnP hB hη hb hC
    M hnM hM hcM us hc
  have he : P * M * projectionWord P us = projectionPrefixDefect P M us +
      P * (M * projectionFreeProduct us) * P := by
    simp only [projectionPrefixDefect, sub_add_cancel]
  refine ⟨he ▸ h.2.2.1.add hfree, ?_⟩
  rw [he, operatorTrace_add h.2.2.1 hfree, add_sub_cancel_right]
  exact (norm_operatorTrace_le_traceNorm h.2.2.1).trans h.2.2.2

end HighDimensionalNeumannPolya
