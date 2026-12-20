module

public import HighDimensionalNeumannPolya.PrefixProjectionWords

/-!
Selected-prefix merging with estimates required only for the finitely
many actual partial products. This preserves a common small factor
from the distinguished source or angular layer. No estimate is imposed
on unrelated products or on an infinite family of prefixes.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]
variable {β : Type*}

omit [CompleteSpace H] [SeparableSpace H] in
theorem projectionPrefix_finite_freeProduct
    (M : ℕ → H →L[ℂ] H) (letter : β → ProjectionLetter H) (us : List β) (k : ℕ)
    (hmerge : ∀ n, (hn : n < us.length) →
      M (k + n + 1) = M (k + n) * (letter us[n]).operator) :
    M k * projectionFreeProduct (us.map letter) = M (k + us.length) := by
  induction us generalizing k with
  | nil => simp only [List.map_nil, projectionFreeProduct, mul_one, List.length_nil,
      Nat.add_zero]
  | cons u us ih =>
    have hstep : M (k + 1) = M k * (letter u).operator := by
      have h := hmerge 0 (by simp only [List.length_cons]; omega)
      change M (k + 0 + 1) = M (k + 0) * (letter u).operator at h
      simpa only [Nat.add_zero] using h
    have htail : ∀ n, (hn : n < us.length) →
        M (k + 1 + n + 1) = M (k + 1 + n) * (letter us[n]).operator := by
      intro n hn
      have h := hmerge (n + 1) (by simp only [List.length_cons]; omega)
      change M (k + (n + 1) + 1) = M (k + (n + 1)) * (letter us[n]).operator at h
      simpa only [Nat.add_right_comm k 1 n, Nat.add_assoc] using h
    rw [List.map_cons, projectionFreeProduct, ← mul_assoc, ← hstep, ih (k + 1) htail]
    congr 1
    simp only [List.length_cons]
    omega

theorem projectionPrefixDefect_finite_estimates
    (P : H →L[ℂ] H) (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (M : ℕ → H →L[ℂ] H) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (letter : β → ProjectionLetter H) (us : List β) (k : ℕ)
    (hmerge : ∀ n, (hn : n < us.length) →
      M (k + n + 1) = M (k + n) * (letter us[n]).operator)
    (hmarked : ∀ n, n ≤ us.length →
      IsHilbertSchmidt (M (k + n) * P - P * M (k + n)) ∧
        hilbertSchmidtNorm (M (k + n) * P - P * M (k + n)) ≤
          η * C (k + n) * Real.sqrt B)
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B (letter u)) :
    IsHilbertSchmidt (projectionPrefixDefect P (M k) (us.map letter)) ∧
      hilbertSchmidtNorm (projectionPrefixDefect P (M k) (us.map letter)) ≤
        η * prefixHilbertSchmidtBudget (fun n _ => n + 1) C letter k us * Real.sqrt B ∧
      IsTraceClass (projectionPrefixDefect P (M k) (us.map letter)) ∧
        traceNorm (projectionPrefixDefect P (M k) (us.map letter)) ≤
          η * prefixTraceBudget (fun n _ => n + 1) C letter k us * B := by
  induction us generalizing k with
  | nil =>
    simp only [List.map_nil, projectionPrefixDefect_nil, prefixHilbertSchmidtBudget,
      prefixTraceBudget, mul_zero, zero_mul, traceNorm_zero, hilbertSchmidtNorm,
      hilbertSchmidtSq_zero, ENNReal.toReal_zero, Real.sqrt_zero]
    exact ⟨isHilbertSchmidt_zero, le_rfl, isTraceClass_zero, le_rfl⟩
  | cons u us ih =>
    have hu := hc u List.mem_cons_self
    have hm := hmarked 0 (by simp only [List.length_cons]; omega)
    simp only [Nat.add_zero] at hm
    have hstep : M (k + 1) = M k * (letter u).operator := by
      have h := hmerge 0 (by simp only [List.length_cons]; omega)
      change M (k + 0 + 1) = M (k + 0) * (letter u).operator at h
      simpa only [Nat.add_zero] using h
    have htailMerge : ∀ n, (hn : n < us.length) →
        M (k + 1 + n + 1) = M (k + 1 + n) * (letter us[n]).operator := by
      intro n hn
      have hn' : n + 1 < (u :: us).length := by simp only [List.length_cons]; omega
      simpa only [List.getElem_cons_succ, Nat.add_right_comm k 1 n, Nat.add_assoc] using
        hmerge (n + 1) hn'
    have htailMarked : ∀ n, n ≤ us.length →
        IsHilbertSchmidt (M (k + 1 + n) * P - P * M (k + 1 + n)) ∧
          hilbertSchmidtNorm (M (k + 1 + n) * P - P * M (k + 1 + n)) ≤
            η * C (k + 1 + n) * Real.sqrt B := by
      intro n hn
      simpa only [Nat.add_right_comm k 1 n, Nat.add_assoc] using hmarked (n + 1) (by
        simp only [List.length_cons]; omega)
    have ht : ∀ v ∈ us, ProjectionLetterControlled P B (letter v) :=
      fun v hv => hc v (List.mem_cons_of_mem u hv)
    have ht' : ∀ v ∈ us.map letter, ProjectionLetterControlled P B v := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact ht w hw
    obtain ⟨hdh, hdhn, hdt, hdtn⟩ := ih (k + 1) htailMerge htailMarked ht
    have he : projectionPrefixDefect P (M k) ((u :: us).map letter) =
        projectionPrefixDefect P (M (k + 1)) (us.map letter) -
          crossChannelProduct P (M k) (letter u).operator *
            projectionWord P (us.map letter) := by
      rw [List.map_cons, projectionPrefixDefect_cons P (M k) hP, ← hstep]
    have hcrossH := crossChannelProduct_isHilbertSchmidt_left hP hm.1
      (C := (letter u).operator)
    have hcrossT := crossChannelProduct_isTraceClass hP hm.1 hu.2.1
    have hy := projectionWord_norm_le P hnP (us.map letter) ht'
    have hsmall : 0 ≤ η * C k * Real.sqrt B :=
      mul_nonneg (mul_nonneg hη (hC k)) (Real.sqrt_nonneg _)
    refine ⟨he ▸ hdh.sub (hcrossH.comp_right _), ?_,
      he ▸ hdt.sub (hcrossT.comp_right _), ?_⟩
    · rw [he]
      apply (hilbertSchmidtNorm_sub_le hdh (hcrossH.comp_right _)).trans
      have hx := (hilbertSchmidtNorm_comp_right_le hcrossH
        (projectionWord P (us.map letter))).trans
          (mul_le_mul hy
            ((crossChannelProduct_hilbertSchmidtNorm_left_le hP hnP hm.1).trans
              (mul_le_mul hu.1 hm.2 (hilbertSchmidtNorm_nonneg _) (letter u).bound.coe_nonneg))
                (hilbertSchmidtNorm_nonneg _) (projectionProductBudget_nonneg _))
      apply (add_le_add hdhn hx).trans_eq
      dsimp only [prefixHilbertSchmidtBudget]
      ring
    · rw [he]
      apply (traceNorm_sub_le hdt (hcrossT.comp_right _)).trans
      have hx := (traceNorm_comp_right_le hcrossT
        (projectionWord P (us.map letter))).trans
          (mul_le_mul hy
            ((crossChannelProduct_traceNorm_le hP hnP hm.1 hu.2.1).trans
              (mul_le_mul hm.2 hu.2.2 (hilbertSchmidtNorm_nonneg _) hsmall))
                ENNReal.toReal_nonneg (projectionProductBudget_nonneg _))
      apply (add_le_add hdtn hx).trans_eq
      dsimp only [prefixTraceBudget]
      calc
        _ = η * prefixTraceBudget (fun n _ => n + 1) C letter (k + 1) us * B +
            η * C k * (letter u).commutatorBound *
              projectionProductBudget (us.map letter) * Real.sqrt B ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hB]; ring

theorem projectionPrefix_finite_relativeTrace
    (P : H →L[ℂ] H) (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (M : ℕ → H →L[ℂ] H) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (letter : β → ProjectionLetter H) (us : List β) (k : ℕ)
    (hmerge : ∀ n, (hn : n < us.length) →
      M (k + n + 1) = M (k + n) * (letter us[n]).operator)
    (hmarked : ∀ n, n ≤ us.length →
      IsHilbertSchmidt (M (k + n) * P - P * M (k + n)) ∧
        hilbertSchmidtNorm (M (k + n) * P - P * M (k + n)) ≤
          η * C (k + n) * Real.sqrt B)
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B (letter u))
    (hfree : IsTraceClass (P * (M k * projectionFreeProduct (us.map letter)) * P)) :
    IsTraceClass (P * M k * projectionWord P (us.map letter)) ∧
      ‖operatorTrace (P * M k * projectionWord P (us.map letter)) -
        operatorTrace (P * (M k * projectionFreeProduct (us.map letter)) * P)‖ ≤
          η * prefixTraceBudget (fun n _ => n + 1) C letter k us * B := by
  have h := projectionPrefixDefect_finite_estimates P hP hnP hB hη M C hC
    letter us k hmerge hmarked hc
  have he : P * M k * projectionWord P (us.map letter) =
      projectionPrefixDefect P (M k) (us.map letter) +
        P * (M k * projectionFreeProduct (us.map letter)) * P := by
    simp only [projectionPrefixDefect, sub_add_cancel]
  refine ⟨he ▸ h.2.2.1.add hfree, ?_⟩
  rw [he, operatorTrace_add h.2.2.1 hfree, add_sub_cancel_right]
  exact (norm_operatorTrace_le_traceNorm h.2.2.1).trans h.2.2.2

end HighDimensionalNeumannPolya
