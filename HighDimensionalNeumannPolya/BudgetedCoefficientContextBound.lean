module

public import HighDimensionalNeumannPolya.BudgetedCoefficientTraceRotation

/-!
A replacement summand has one constant chosen only from the original
anchor, the common cutoff and its finite scalar budget context. The
constant precedes all actual coefficient symbols and approximation errors.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem coefficientContextSourceBudgets_length (A : CompactRadialProfile) (T : ℝ)
    (c : List CoefficientApproximationBudget × CoefficientApproximationBudget ×
      List CoefficientApproximationBudget) :
    (coefficientContextSourceBudgets A T c).length = (c.1 ++ c.2.1 :: c.2.2).length := by
  simp only [coefficientContextSourceBudgets, List.length_cons, List.length_append, List.length_map]
  omega

theorem exists_coefficientContextTrace_constant (A C : CompactRadialProfile) (T : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ)
    (u : List CoefficientApproximationBudget × CoefficientApproximationBudget ×
      List CoefficientApproximationBudget) (hn : 2 ≤ (u.1 ++ u.2.1 :: u.2.2).length) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ, ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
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
        η * K * relativeHeatMass Ω hfinite := by
  have hn' : 2 ≤ (coefficientContextSourceBudgets A T u).length := by
    rw [coefficientContextSourceBudgets_length]
    exact hn
  obtain ⟨K, hK, hbound⟩ := exists_budgetedSourceTrace_constant C T
    u.2.1.errorCommutatorBound τ hτ (coefficientContextSourceBudgets A T u) hn'
  refine ⟨K, hK, ?_⟩
  intro d Ω hfinite hpos hd c hu η hη hm hmc hcnm v t hAt hCt hC hAC hAm hc ht htT hp
  have hnactual : 2 ≤ (c.1 ++ c.2.1 :: c.2.2).length := by
    have h := congrArg (fun x : List CoefficientApproximationBudget ×
      CoefficientApproximationBudget × List CoefficientApproximationBudget =>
        (x.1 ++ x.2.1 :: x.2.2).length) hu
    simp only [List.length_append, List.length_cons, List.length_map] at h
    simp only [List.length_append, List.length_cons] at hn ⊢
    omega
  let as := coefficientContextAnchoredWord A v T c
  have has : as.map BudgetedSourceLetter.budget = coefficientContextSourceBudgets A T u := by
    rw [coefficientContextAnchoredWord_budgets, hu]
  have hCs : ∀ a ∈ as, ∀ ξ,
      (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ = a.weight.symbol.symbol ξ := by
    intro a ha ξ
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hAC ξ
    · rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        exact (hC q (List.mem_append_right _ (List.mem_cons_of_mem c.2.1 hq)) ξ).1
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        exact (hC q (List.mem_append_left _ hq) ξ).2
  have hAs := A.letter_controlled Ω hfinite hpos hd hAt ht htT hp
  have hcontrols : ∀ a ∈ as,
      ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite) a.weight.letter := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hAs
    · rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        exact (hc q (List.mem_append_right _ (List.mem_cons_of_mem c.2.1 hq))).1
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        exact (hc q (List.mem_append_left _ hq)).2
  rw [coefficientContextTrace_rotation Ω hfinite v T τ hτ A C c hnactual hC hAC hAm]
  exact hbound d Ω hfinite hpos hd as has η hη c.2.1.errorSymbol hm hmc hcnm
    v t hCt hCs hcontrols ht htT hp

end HighDimensionalNeumannPolya
