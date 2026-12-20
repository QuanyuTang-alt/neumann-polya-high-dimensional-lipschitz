module

public import HighDimensionalNeumannPolya.PrefixProjectionWords

/-!
Two-sided Hilbert--Schmidt reduction for distinguished prefixes and
cyclic traces meeting one weighted position factor. The small prefix
factor survives through the complementary projection path.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {α β : Type*}

theorem projectionPrefix_reduction (P : H →L[ℂ] H) (hP : P * P = P)
    (hnP : ‖P‖ ≤ 1) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (M : α → H →L[ℂ] H) (advance : α → β → α) (C : α → ℝ)
    (hC : ∀ z, 0 ≤ C z) (letter : β → ProjectionLetter H) (us : List β)
    (hmerge : ∀ z u, u ∈ us → M (advance z u) = M z * (letter u).operator)
    (hmarked : ∀ z, IsHilbertSchmidt (M z * P - P * M z) ∧
      hilbertSchmidtNorm (M z * P - P * M z) ≤ η * C z * Real.sqrt B)
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B (letter u)) (z : α) :
    let Y := P * M z * projectionWord P (us.map letter)
    let U := M z * projectionFreeProduct (us.map letter)
    let K := prefixHilbertSchmidtBudget advance C letter z us + C (us.foldl advance z)
    IsHilbertSchmidt (Y - U * P) ∧
      IsHilbertSchmidt (Y - P * U) ∧
        hilbertSchmidtNorm (Y - U * P) ≤ η * K * Real.sqrt B ∧
          hilbertSchmidtNorm (Y - P * U) ≤ η * K * Real.sqrt B := by
  let Y := P * M z * projectionWord P (us.map letter)
  let U := M z * projectionFreeProduct (us.map letter)
  obtain ⟨hdef, hdn, _, _⟩ := projectionPrefixDefect_estimates P hP hnP hB hη
    M advance C hC letter us hmerge hmarked hc z
  have heU : U = M (us.foldl advance z) := projectionPrefix_freeProduct M advance letter us hmerge z
  have hcomm : IsHilbertSchmidt (U * P - P * U) := heU ▸ (hmarked _).1
  have hcn : hilbertSchmidtNorm (U * P - P * U) ≤
      η * C (us.foldl advance z) * Real.sqrt B := by rw [heU]; exact (hmarked _).2
  have hright : Y - U * P =
      projectionPrefixDefect P (M z) (us.map letter) - (U * P - P * U) * P := by
    dsimp only [Y, U, projectionPrefixDefect]
    noncomm_ring
    simp only [hP]
  have hleft : Y - P * U =
      projectionPrefixDefect P (M z) (us.map letter) + P * (U * P - P * U) := by
    have hPP (X : H →L[ℂ] H) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
    dsimp only [Y, U, projectionPrefixDefect]
    noncomm_ring
    simp only [hPP]
  refine ⟨hright ▸ hdef.sub (hcomm.comp_right P), hleft ▸ hdef.add (hcomm.comp_left P), ?_, ?_⟩
  · rw [hright]
    exact ((hilbertSchmidtNorm_sub_le hdef (hcomm.comp_right P)).trans
      (add_le_add hdn ((hilbertSchmidtNorm_mul_contraction_right hcomm hnP).trans hcn))).trans_eq
        (by ring)
  · rw [hleft]
    exact ((hilbertSchmidtNorm_add_le hdef (hcomm.comp_left P)).trans
      (add_le_add hdn ((hilbertSchmidtNorm_mul_contraction_left hcomm hnP).trans hcn))).trans_eq
        (by ring)

theorem onePositionFactor_prefix_trace_le (P : H →L[ℂ] H) (hP : P * P = P)
    (hnP : ‖P‖ ≤ 1) {B η s K : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (M : α → H →L[ℂ] H) (advance : α → β → α) (C : α → ℝ)
    (hC : ∀ z, 0 ≤ C z) (letter : β → ProjectionLetter H) (us : List β)
    (hmerge : ∀ z u, u ∈ us → M (advance z u) = M z * (letter u).operator)
    (hmarked : ∀ z, IsHilbertSchmidt (M z * P - P * M z) ∧
      hilbertSchmidtNorm (M z * P - P * M z) ≤ η * C z * Real.sqrt B)
    (hc : ∀ u ∈ us, ProjectionLetterControlled P B (letter u)) (z : α)
    (S : H →L[ℂ] H) (hS : IsHilbertSchmidt S) (hnS : hilbertSchmidtNorm S ≤ s * Real.sqrt B)
    (hfree : IsTraceClass (P * (M z * projectionFreeProduct (us.map letter)) * S))
    (hnfree : ‖operatorTrace (P * (M z * projectionFreeProduct (us.map letter)) * S)‖ ≤ η * K * B) :
    IsTraceClass ((P * M z * projectionWord P (us.map letter)) * S) ∧
      ‖operatorTrace ((P * M z * projectionWord P (us.map letter)) * S)‖ ≤
        η * (s * (prefixHilbertSchmidtBudget advance C letter z us +
          C (us.foldl advance z)) + K) * B := by
  let Y := P * M z * projectionWord P (us.map letter)
  let U := M z * projectionFreeProduct (us.map letter)
  let D := prefixHilbertSchmidtBudget advance C letter z us + C (us.foldl advance z)
  have hred := projectionPrefix_reduction P hP hnP hB hη M advance C hC
    letter us hmerge hmarked hc z
  have herror : IsTraceClass ((Y - P * U) * S) := hilbertSchmidt_mul_isTraceClass hred.2.1 hS
  have hD : 0 ≤ D := add_nonneg (prefixHilbertSchmidtBudget_nonneg advance C hC letter z us) (hC _)
  have herr : ‖operatorTrace ((Y - P * U) * S)‖ ≤ η * s * D * B := by
    apply (norm_operatorTrace_le_traceNorm herror).trans
    apply (traceNorm_hilbertSchmidt_mul_le hred.2.1 hS).trans
    apply (mul_le_mul hred.2.2.2 hnS (hilbertSchmidtNorm_nonneg _) (by positivity)).trans_eq
    calc
      _ = η * s * D * Real.sqrt B ^ 2 := by dsimp only [D]; ring
      _ = _ := by rw [Real.sq_sqrt hB]
  have he : Y * S = (Y - P * U) * S + P * U * S := by noncomm_ring
  refine ⟨he ▸ herror.add hfree, ?_⟩
  change ‖operatorTrace (Y * S)‖ ≤ _
  rw [he, operatorTrace_add herror hfree]
  exact ((norm_add_le _ _).trans (add_le_add herr hnfree)).trans_eq (by dsimp only [D]; ring)

end HighDimensionalNeumannPolya
