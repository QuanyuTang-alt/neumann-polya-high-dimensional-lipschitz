module

public import HighDimensionalNeumannPolya.BudgetedCoefficientContextBound

/-!
One scalar constant controls the genuine full relative trace difference.
It is chosen before all dimensions, domains, symbols and approximation
accuracies, from a fixed finite coefficient budget list.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem complex_list_norm_sum_le (as : List ℂ) (C : ℝ)
    (h : ∀ z ∈ as, ‖z‖ ≤ C) : ‖as.sum‖ ≤ as.length * C := by
  induction as with
  | nil => simp only [List.sum_nil, norm_zero, List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | cons z as ih =>
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem z hw))
    calc
      ‖(z :: as).sum‖ = ‖z + as.sum‖ := rfl
      _ ≤ ‖z‖ + ‖as.sum‖ := norm_add_le _ _
      _ ≤ C + as.length * C := add_le_add (h z List.mem_cons_self) ht
      _ = (z :: as).length * C := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring

set_option maxHeartbeats 1200000 in
theorem exists_budgetedCoefficientTrace_constant (A C : CompactRadialProfile) (T : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (us : List CoefficientApproximationBudget) (hn : 2 ≤ us.length) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ, ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → 4 ≤ d →
      ∀ as : List (BudgetedCoefficientReplacement d),
      as.map BudgetedCoefficientReplacement.budget = us →
      ∀ η : ℝ, 0 < η →
      (∀ a ∈ as, (∀ ξ, ‖a.errorSymbol.symbol ξ‖ ≤ η) ∧
        IsHilbertSchmidt (positionCommutator Ω a.errorSymbol) ∧
        hilbertSchmidtNorm (positionCommutator Ω a.errorSymbol) ≤
          η * a.budget.errorCommutatorBound * Real.sqrt (relativeHeatMass Ω hfinite)) →
      ∀ v t : ℝ, v + A.radius ≤ t → v + C.radius ≤ t →
      (∀ a ∈ as, ∀ ξ, (C.symbol v).symbol ξ * a.original.symbol ξ = a.original.symbol ξ ∧
        (C.symbol v).symbol ξ * a.approximation.symbol ξ = a.approximation.symbol ξ) →
      (∀ ξ : Point d, (C.symbol v).symbol ξ * (A.symbol v).symbol ξ = (A.symbol v).symbol ξ) →
      (∀ a ∈ as, ∀ ξ, a.errorSymbol.symbol ξ * (A.symbol v).symbol ξ = a.errorSymbol.symbol ξ) →
      (∀ a ∈ as,
        ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
          a.originalLetter.weight.letter ∧
        ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
          a.approximationLetter.weight.letter) →
      0 ≤ t → t ≤ T → 2 * |t| ≤ (d : ℝ) / 2 →
      ‖budgetedSourceRelativeTrace Ω τ hτ (as.map BudgetedCoefficientReplacement.approximationLetter) -
        budgetedSourceRelativeTrace Ω τ hτ (as.map BudgetedCoefficientReplacement.originalLetter)‖ ≤
          η * K * relativeHeatMass Ω hfinite := by
  let P (u : List CoefficientApproximationBudget × CoefficientApproximationBudget ×
      List CoefficientApproximationBudget) (K : ℝ) : Prop :=
    ∀ d : ℕ, ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → 4 ≤ d →
      ∀ c : List (BudgetedCoefficientReplacement d) × BudgetedCoefficientReplacement d ×
        List (BudgetedCoefficientReplacement d),
      (c.1.map BudgetedCoefficientReplacement.budget, c.2.1.budget,
        c.2.2.map BudgetedCoefficientReplacement.budget) = u →
      ∀ η : ℝ, 0 < η → (∀ ξ, ‖c.2.1.errorSymbol.symbol ξ‖ ≤ η) →
      IsHilbertSchmidt (positionCommutator Ω c.2.1.errorSymbol) →
      hilbertSchmidtNorm (positionCommutator Ω c.2.1.errorSymbol) ≤
        η * u.2.1.errorCommutatorBound * Real.sqrt (relativeHeatMass Ω hfinite) →
      ∀ v t : ℝ, v + A.radius ≤ t → v + C.radius ≤ t →
      (∀ a ∈ c.1 ++ c.2.1 :: c.2.2, ∀ ξ,
        (C.symbol v).symbol ξ * a.original.symbol ξ = a.original.symbol ξ ∧
        (C.symbol v).symbol ξ * a.approximation.symbol ξ = a.approximation.symbol ξ) →
      (∀ ξ : Point d, (C.symbol v).symbol ξ * (A.symbol v).symbol ξ = (A.symbol v).symbol ξ) →
      (∀ ξ, c.2.1.errorSymbol.symbol ξ * (A.symbol v).symbol ξ = c.2.1.errorSymbol.symbol ξ) →
      (∀ a ∈ c.1 ++ c.2.1 :: c.2.2,
        ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
          a.originalLetter.weight.letter ∧
        ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
          a.approximationLetter.weight.letter) →
      0 ≤ t → t ≤ T → 2 * |t| ≤ (d : ℝ) / 2 →
      ‖budgetedSourceRelativeTrace Ω τ hτ (coefficientContextErrorWord c)‖ ≤
        η * K * relativeHeatMass Ω hfinite
  have hmono : ∀ u, ∀ K L : ℝ, K ≤ L → P u K → P u L := by
    intro u K L hKL hb d Ω hfinite hpos hd c hu η hη hm hmc hcnm v t hAt hCt hC hAC hAm hc ht htT hp
    exact smallTrace_bound_enlarge_constant hη.le (relativeHeatMass_nonneg Ω hfinite hpos hd)
      hKL (hb d Ω hfinite hpos hd c hu η hη hm hmc hcnm v t hAt hCt hC hAC hAm hc ht htT hp)
  have hex : ∀ u ∈ coefficientReplacementContexts us, ∃ K : ℝ, 0 ≤ K ∧ P u K := by
    intro u hu
    have hnu : 2 ≤ (u.1 ++ u.2.1 :: u.2.2).length := by
      rw [← coefficientReplacementContexts_decomposition us u hu]
      exact hn
    exact exists_coefficientContextTrace_constant A C T τ hτ u hnu
  obtain ⟨K, hK, hbound⟩ := exists_common_list_bound (coefficientReplacementContexts us) P hmono hex
  refine ⟨us.length * K, mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩
  intro d Ω hfinite hpos hd as has η hη herr v t hAt hCt hC hAC hA hc ht htT hp
  have hlen : as.length = us.length := by
    rw [← has, List.length_map]
  have hnactual : 2 ≤ as.length := hlen ▸ hn
  have hstep (c) (hcmem : c ∈ coefficientReplacementContexts as) :
      ‖budgetedSourceRelativeTrace Ω τ hτ (coefficientContextErrorWord c)‖ ≤
        η * K * relativeHeatMass Ω hfinite := by
    have hctx := coefficientReplacementContexts_decomposition as c hcmem
    let u := (c.1.map BudgetedCoefficientReplacement.budget, c.2.1.budget,
      c.2.2.map BudgetedCoefficientReplacement.budget)
    have humem : u ∈ coefficientReplacementContexts us := by
      rw [← has, coefficientReplacementContexts_map]
      exact List.mem_map.mpr ⟨c, hcmem, rfl⟩
    have hq : c.2.1 ∈ as := hctx ▸ List.mem_append_right _ List.mem_cons_self
    have he := herr c.2.1 hq
    exact hbound u humem d Ω hfinite hpos hd c rfl η hη he.1 he.2.1 he.2.2
      v t hAt hCt (hctx ▸ hC) hAC (hA c.2.1 hq) (hctx ▸ hc) ht htT hp
  rw [budgetedCoefficientTrace_context_sum Ω hfinite v τ hτ C as hnactual hC]
  have hb := complex_list_norm_sum_le
    ((coefficientReplacementContexts as).map
      (fun c => budgetedSourceRelativeTrace Ω τ hτ (coefficientContextErrorWord c)))
    (η * K * relativeHeatMass Ω hfinite) (by
      intro z hz
      obtain ⟨c, hcmem, rfl⟩ := List.mem_map.mp hz
      exact hstep c hcmem)
  rw [List.length_map, coefficientReplacementContexts_length, hlen] at hb
  calc
    _ ≤ us.length * (η * K * relativeHeatMass Ω hfinite) := hb
    _ = η * (us.length * K) * relativeHeatMass Ω hfinite := by ring

end HighDimensionalNeumannPolya
