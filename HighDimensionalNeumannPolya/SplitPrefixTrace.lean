module

public import HighDimensionalNeumannPolya.PrefixProjectionWords

/-!
A distinguished multiplier and a smooth test at an arbitrary place in
a projection word. Every error keeps the distinguished commutator
gain, including the merge across the test.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {α β : Type*}

def splitPrefixDefect (P M F : H →L[ℂ] H)
    (us vs : List (ProjectionLetter H)) : H →L[ℂ] H :=
  P * M * projectionWord P us * F * projectionWord P vs -
    P * (M * projectionFreeProduct us * F * projectionFreeProduct vs) * P

def splitPrefixTraceBudget (advance : α → β → α) (C D : α → ℝ)
    (letter : β → ProjectionLetter H) (q e : ℝ) (z : α) (us vs : List β) : ℝ :=
  (q * prefixTraceBudget advance C letter z us + C (us.foldl advance z) * e) *
    projectionProductBudget (vs.map letter) +
      prefixTraceBudget advance D letter (us.foldl advance z) vs

omit [CompleteSpace H] [SeparableSpace H] in
theorem splitPrefixDefect_eq (P M F : H →L[ℂ] H) (hP : P * P = P)
    (us vs : List (ProjectionLetter H)) :
    splitPrefixDefect P M F us vs =
      projectionPrefixDefect P M us * F * projectionWord P vs -
        crossChannelProduct P (M * projectionFreeProduct us) F * projectionWord P vs +
          projectionPrefixDefect P (M * projectionFreeProduct us * F) vs := by
  have hy := projectionWord_left P hP vs
  simp only [splitPrefixDefect, projectionPrefixDefect, crossChannelProduct]
  noncomm_ring
  simp only [hy]
  abel

theorem splitPrefixDefect_traceNorm_le
    (P : H →L[ℂ] H) (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    {B η q e : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hq : 0 ≤ q) (_he : 0 ≤ e)
    (M : α → H →L[ℂ] H) (advance : α → β → α) (C D : α → ℝ)
    (hC : ∀ z, 0 ≤ C z) (hD : ∀ z, 0 ≤ D z)
    (letter : β → ProjectionLetter H) (us vs : List β)
    (hmerge : ∀ z u, u ∈ us ++ vs → M (advance z u) = M z * (letter u).operator)
    (hmarked : ∀ z, IsHilbertSchmidt (M z * P - P * M z) ∧
      hilbertSchmidtNorm (M z * P - P * M z) ≤ η * C z * Real.sqrt B)
    (F : H →L[ℂ] H) (hnF : ‖F‖ ≤ q)
    (hF : IsHilbertSchmidt (F * P - P * F))
    (hnFc : hilbertSchmidtNorm (F * P - P * F) ≤ e * Real.sqrt B)
    (hcomm : ∀ u ∈ vs, F * (letter u).operator = (letter u).operator * F)
    (hmarkedF : ∀ z, IsHilbertSchmidt (M z * F * P - P * M z * F) ∧
      hilbertSchmidtNorm (M z * F * P - P * M z * F) ≤ η * D z * Real.sqrt B)
    (hc : ∀ u ∈ us ++ vs, ProjectionLetterControlled P B (letter u)) (z : α) :
    IsTraceClass (splitPrefixDefect P (M z) F (us.map letter) (vs.map letter)) ∧
      traceNorm (splitPrefixDefect P (M z) F (us.map letter) (vs.map letter)) ≤
        η * splitPrefixTraceBudget advance C D letter q e z us vs * B := by
  have hus (u : β) (hu : u ∈ us) : u ∈ us ++ vs := List.mem_append_left vs hu
  have hvs (u : β) (hu : u ∈ vs) : u ∈ us ++ vs := List.mem_append_right us hu
  have h₁ := projectionPrefixDefect_estimates P hP hnP hB hη M advance C hC
    letter us (fun s u hu => hmerge s u (hus u hu)) hmarked
    (fun u hu => hc u (hus u hu)) z
  have hmF (s : α) (u : β) (hu : u ∈ vs) :
      M (advance s u) * F = (M s * F) * (letter u).operator := by
    rw [hmerge s u (hvs u hu), mul_assoc, ← hcomm u hu, ← mul_assoc]
  have h₃ := projectionPrefixDefect_estimates P hP hnP hB hη (fun s => M s * F)
    advance D hD letter vs hmF (by simpa only [mul_assoc] using hmarkedF)
    (fun u hu => hc u (hvs u hu)) (us.foldl advance z)
  have hm := hmarked (us.foldl advance z)
  have h₂ := crossChannelProduct_isTraceClass hP hm.1 hF
  have hn₂ : traceNorm (crossChannelProduct P (M (us.foldl advance z)) F) ≤
      η * C (us.foldl advance z) * e * B := by
    apply (crossChannelProduct_traceNorm_le hP hnP hm.1 hF).trans
    apply (mul_le_mul hm.2 hnFc (hilbertSchmidtNorm_nonneg _)
      (mul_nonneg (mul_nonneg hη (hC _)) (Real.sqrt_nonneg _))).trans_eq
    calc
      _ = η * C (us.foldl advance z) * e * Real.sqrt B ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hB]
  have hnY := projectionWord_norm_le P hnP (vs.map letter) (by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact hc v (hvs v hv))
  have ht₁ := (h₁.2.2.1.comp_right F).comp_right (projectionWord P (vs.map letter))
  have ht₂ := h₂.comp_right (projectionWord P (vs.map letter))
  have hn₁ : traceNorm
      (projectionPrefixDefect P (M z) (us.map letter) * F * projectionWord P (vs.map letter)) ≤
      projectionProductBudget (vs.map letter) *
        (q * (η * prefixTraceBudget advance C letter z us * B)) := by
    apply (traceNorm_comp_right_le (h₁.2.2.1.comp_right F) _).trans
    exact mul_le_mul hnY
      ((traceNorm_comp_right_le h₁.2.2.1 F).trans
        (mul_le_mul hnF h₁.2.2.2 ENNReal.toReal_nonneg hq))
      ENNReal.toReal_nonneg (projectionProductBudget_nonneg _)
  have hn₂Y : traceNorm
      (crossChannelProduct P (M (us.foldl advance z)) F * projectionWord P (vs.map letter)) ≤
      projectionProductBudget (vs.map letter) *
        (η * C (us.foldl advance z) * e * B) :=
    (traceNorm_comp_right_le h₂ _).trans
      (mul_le_mul hnY hn₂ ENNReal.toReal_nonneg (projectionProductBudget_nonneg _))
  rw [splitPrefixDefect_eq P (M z) F hP,
    projectionPrefix_freeProduct M advance letter us (fun s u hu => hmerge s u (hus u hu))]
  refine ⟨(ht₁.sub ht₂).add h₃.2.2.1, ?_⟩
  exact ((traceNorm_add_le (ht₁.sub ht₂) h₃.2.2.1).trans
    (add_le_add ((traceNorm_sub_le ht₁ ht₂).trans (add_le_add hn₁ hn₂Y)) h₃.2.2.2)).trans_eq
      (by dsimp only [splitPrefixTraceBudget]; ring)

theorem splitPrefix_relativeTrace
    (P : H →L[ℂ] H) (hP : P * P = P) (hnP : ‖P‖ ≤ 1)
    {B η q e : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hq : 0 ≤ q) (he : 0 ≤ e)
    (M : α → H →L[ℂ] H) (advance : α → β → α) (C D : α → ℝ)
    (hC : ∀ z, 0 ≤ C z) (hD : ∀ z, 0 ≤ D z)
    (letter : β → ProjectionLetter H) (us vs : List β)
    (hmerge : ∀ z u, u ∈ us ++ vs → M (advance z u) = M z * (letter u).operator)
    (hmarked : ∀ z, IsHilbertSchmidt (M z * P - P * M z) ∧
      hilbertSchmidtNorm (M z * P - P * M z) ≤ η * C z * Real.sqrt B)
    (F : H →L[ℂ] H) (hnF : ‖F‖ ≤ q)
    (hF : IsHilbertSchmidt (F * P - P * F))
    (hnFc : hilbertSchmidtNorm (F * P - P * F) ≤ e * Real.sqrt B)
    (hcomm : ∀ u ∈ vs, F * (letter u).operator = (letter u).operator * F)
    (hmarkedF : ∀ z, IsHilbertSchmidt (M z * F * P - P * M z * F) ∧
      hilbertSchmidtNorm (M z * F * P - P * M z * F) ≤ η * D z * Real.sqrt B)
    (hc : ∀ u ∈ us ++ vs, ProjectionLetterControlled P B (letter u)) (z : α)
    (hfree : IsTraceClass
      (P * (M z * projectionFreeProduct (us.map letter) * F *
        projectionFreeProduct (vs.map letter)) * P)) :
    IsTraceClass (P * M z * projectionWord P (us.map letter) * F *
      projectionWord P (vs.map letter)) ∧
    ‖operatorTrace (P * M z * projectionWord P (us.map letter) * F *
      projectionWord P (vs.map letter)) -
      operatorTrace (P * (M z * projectionFreeProduct (us.map letter) * F *
        projectionFreeProduct (vs.map letter)) * P)‖ ≤
      η * splitPrefixTraceBudget advance C D letter q e z us vs * B := by
  have h := splitPrefixDefect_traceNorm_le P hP hnP hB hη hq he M advance C D hC hD
    letter us vs hmerge hmarked F hnF hF hnFc hcomm hmarkedF hc z
  have hx : P * M z * projectionWord P (us.map letter) * F * projectionWord P (vs.map letter) =
      splitPrefixDefect P (M z) F (us.map letter) (vs.map letter) +
        P * (M z * projectionFreeProduct (us.map letter) * F *
          projectionFreeProduct (vs.map letter)) * P := by
    simp only [splitPrefixDefect, sub_add_cancel]
  refine ⟨hx ▸ h.1.add hfree, ?_⟩
  rw [hx, operatorTrace_add h.1 hfree, add_sub_cancel_right]
  exact (norm_operatorTrace_le_traceNorm h.1).trans h.2

end HighDimensionalNeumannPolya
