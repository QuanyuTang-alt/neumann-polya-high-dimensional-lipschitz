module

public import HighDimensionalNeumannPolya.RetainedFrameWord

/-!
Simultaneous separated approximation of every coefficient of the actual
retained word. Both the relative trace constant and the dimension threshold
are fixed before the accuracy, the polynomials and all physical instances.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1600000 in
theorem retainedFrameWord_relativeTrace_approximation_with_C1 {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η → η ≤ 1 →
      ∃ ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X],
      (∀ s, retainedCoefficientC1Error a δ s.radiusParameter s.powers
        s.radial s.angular s.parameter (ps s).1 (ps s).2 η) ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) → ∀ U : OrthogonalFrame d,
      ‖retainedFrameWordTraceError Ω ε ha hδ t r τ hτ xs ps U‖ ≤
        η * K * relativeHeatMass Ω hfinite := by
  have hchoices (s : RetainedFrameCoefficient) :=
    exists_retainedSeparatedFrame_uniform_control_with_C1 ha hδ ε s.radiusParameter
      s.powers s.radial s.angular s.parameter
  choose M ns hcontrols using hchoices
  let D (s : RetainedFrameCoefficient) : ℝ≥0 :=
    ⟨Real.sqrt (scalarPullbackHeatConstant ε s.radial.radius), Real.sqrt_nonneg _⟩
  let b (s : RetainedFrameCoefficient) : CoefficientApproximationBudget :=
    ⟨M s, M s * D s, D s, s.kind⟩
  let us := xs.map RetainedFrameCoefficient.radial
  let A := radialEndpointCutoff us
  let C := radialEndpointCutoff (A :: us)
  let T : ℝ := max (A.radius : ℝ) C.radius
  have hT : 0 ≤ T := A.radius.coe_nonneg.trans (le_max_left _ _)
  have hAt : (A.radius : ℝ) ≤ T := le_max_left _ _
  have hCt : (C.radius : ℝ) ≤ T := le_max_right _ _
  obtain ⟨n, hnT⟩ := exists_nat_ge (4 * T)
  have hnb : 2 ≤ (xs.map b).length := by rw [List.length_map]; exact hn
  obtain ⟨K, hK, hbound⟩ := exists_budgetedCoefficientTrace_constant A C T τ hτ (xs.map b) hnb
  let n₀ := (xs.map ns).sum
  refine ⟨K, hK, max 4 (max n₀ n), ?_⟩
  intro η hη hη1
  choose qs ws hqw using fun s => hcontrols s η hη hη1
  let ps (s : RetainedFrameCoefficient) : ℝ[X] × ℝ[X] := (qs s, ws s)
  refine ⟨ps, fun s => (hqw s).1, ?_⟩
  intro d hd Ω hfinite hpos t r hr U
  have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
  have hdn₀ : n₀ ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hdn : n ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hp : 2 * |T| ≤ (d : ℝ) / 2 := by
    have hnd : (n : ℝ) ≤ d := by exact_mod_cast hdn
    rw [abs_of_nonneg hT]
    linarith only [hnT, hnd]
  have hns (s : RetainedFrameCoefficient) (hs : s ∈ xs) : ns s ≤ d :=
    (List.le_sum_of_mem (List.mem_map.mpr ⟨s, hs, rfl⟩)).trans hdn₀
  have hlocal (s : {s : RetainedFrameCoefficient // s ∈ xs}) :=
    (hqw s.val).2 d (hns s.val s.property) Ω hfinite hpos t r hr U
  let p (s : {s : RetainedFrameCoefficient // s ∈ xs}) : BudgetedCoefficientReplacement d :=
    ⟨s.val.originalSymbol ε ha hδ t r U,
      s.val.approximationSymbol ε t r (qs s.val) (ws s.val) U, b s.val,
      fun ξ => (hlocal s).1 ξ |>.1, fun ξ => (hlocal s).1 ξ |>.2.1⟩
  let as := xs.attach.map p
  have has : as.map BudgetedCoefficientReplacement.budget = xs.map b := by
    simp only [as, List.map_map, Function.comp_def, p, List.attach_map_val]
  have hsmall : ∀ z ∈ as, (∀ ξ, ‖z.errorSymbol.symbol ξ‖ ≤ η) ∧
      IsHilbertSchmidt (positionCommutator Ω z.errorSymbol) ∧
      hilbertSchmidtNorm (positionCommutator Ω z.errorSymbol) ≤
        η * z.budget.errorCommutatorBound * Real.sqrt (relativeHeatMass Ω hfinite) := by
    intro z hz
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hz
    exact ⟨fun ξ => (hlocal s).1 ξ |>.2.2, (hlocal s).2.2.2⟩
  have hsus (s : {s : RetainedFrameCoefficient // s ∈ xs}) : s.val.radial ∈ us :=
    List.mem_map.mpr ⟨s.val, s.property, rfl⟩
  have hcut : ∀ z ∈ as, ∀ ξ,
      (C.symbol 0).symbol ξ * z.original.symbol ξ = z.original.symbol ξ ∧
      (C.symbol 0).symbol ξ * z.approximation.symbol ξ = z.approximation.symbol ξ := by
    intro z hz ξ
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hz
    constructor
    · rw [mul_comm]
      exact s.val.originalSymbol_cutoff ε ha hδ t r (A :: us)
        (List.mem_cons_of_mem A (hsus s)) U ξ
    · rw [mul_comm]
      exact s.val.approximationSymbol_cutoff ε t r (qs s.val) (ws s.val) (A :: us)
        (List.mem_cons_of_mem A (hsus s)) U ξ
  have hAC : ∀ ξ : Point d, (C.symbol 0).symbol ξ * (A.symbol 0).symbol ξ = (A.symbol 0).symbol ξ := by
    intro ξ
    change ((radialEndpointCutoff (A :: us)).profile (shellX d 0 ξ) : ℂ) *
      (A.profile (shellX d 0 ξ) : ℂ) = _
    rw [← Complex.ofReal_mul, radialEndpointCutoff_mul_profile _ _ List.mem_cons_self]
    rfl
  have hanchor : ∀ z ∈ as, ∀ ξ,
      z.errorSymbol.symbol ξ * (A.symbol 0).symbol ξ = z.errorSymbol.symbol ξ := by
    intro z hz ξ
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hz
    change ((s.val.approximationSymbol ε t r (qs s.val) (ws s.val) U).symbol ξ -
      (s.val.originalSymbol ε ha hδ t r U).symbol ξ) * (A.symbol 0).symbol ξ = _
    rw [sub_mul, s.val.originalSymbol_cutoff ε ha hδ t r us (hsus s) U ξ,
      s.val.approximationSymbol_cutoff ε t r (qs s.val) (ws s.val) us (hsus s) U ξ]
    rfl
  have hc : ∀ z ∈ as,
      ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
        z.originalLetter.weight.letter ∧
      ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
        z.approximationLetter.weight.letter := by
    intro z hz
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hz
    have ho := (hlocal s).2.1
    have hg := (hlocal s).2.2.1
    exact ⟨(p s).originalLetter.weight.letter_controlled Ω _ ho.1 ho.2,
      (p s).approximationLetter.weight.letter_controlled Ω _ hg.1 hg.2⟩
  have h := hbound d Ω hfinite hpos hd4 as has η (by exact_mod_cast hη) hsmall 0 T
    (by simpa only [zero_add] using hAt) (by simpa only [zero_add] using hCt)
    hcut hAC hanchor hc hT le_rfl hp
  have he :
      budgetedSourceRelativeTrace Ω τ hτ (as.map BudgetedCoefficientReplacement.approximationLetter) -
        budgetedSourceRelativeTrace Ω τ hτ (as.map BudgetedCoefficientReplacement.originalLetter) =
      retainedFrameWordTraceError Ω ε ha hδ t r τ hτ xs ps U := by
    have haop : xs.attach.map (fun s => (s.val.approximationSymbol ε t r (qs s.val) (ws s.val) U).operator
        volume * s.val.kind.operator Ω τ hτ) =
        xs.map (fun s => (s.approximationSymbol ε t r (qs s) (ws s) U).operator
          volume * s.kind.operator Ω τ hτ) :=
      List.attach_map_val (l := xs) (f := fun s =>
        (s.approximationSymbol ε t r (qs s) (ws s) U).operator volume * s.kind.operator Ω τ hτ)
    have hoop : xs.attach.map (fun s => (s.val.originalSymbol ε ha hδ t r U).operator
        volume * s.val.kind.operator Ω τ hτ) =
        xs.map (fun s => (s.originalSymbol ε ha hδ t r U).operator
          volume * s.kind.operator Ω τ hτ) :=
      List.attach_map_val (l := xs) (f := fun s =>
        (s.originalSymbol ε ha hδ t r U).operator volume * s.kind.operator Ω τ hτ)
    have hk : xs.attach.map (fun s => s.val.kind.freeScalar) =
        xs.map (fun s => s.kind.freeScalar) :=
      List.attach_map_val (l := xs) (f := fun s => s.kind.freeScalar)
    have hfa (ξ : Point d) :
        xs.attach.map (fun s => (s.val.approximationSymbol ε t r (qs s.val) (ws s.val) U).symbol ξ) =
          xs.map (fun s => (s.approximationSymbol ε t r (qs s) (ws s) U).symbol ξ) :=
      List.attach_map_val (l := xs) (f := fun s =>
        (s.approximationSymbol ε t r (qs s) (ws s) U).symbol ξ)
    have hfo (ξ : Point d) :
        xs.attach.map (fun s => (s.val.originalSymbol ε ha hδ t r U).symbol ξ) =
          xs.map (fun s => (s.originalSymbol ε ha hδ t r U).symbol ξ) :=
      List.attach_map_val (l := xs) (f := fun s =>
        (s.originalSymbol ε ha hδ t r U).symbol ξ)
    simp only [budgetedSourceRelativeTrace, budgetedSourceWordOperator,
      budgetedSourceFreeCoefficient, budgetedSourceFreeSymbol, boundedSymbolProduct_symbol,
      retainedFrameWordTraceError, scalarSourceRelativeTrace, scalarSourceWordOperator,
      scalarSourceFreeValue, as, List.map_map, Function.comp_def,
      BudgetedSourceLetter.operator, BudgetedSymbol.boundedSymbol,
      BudgetedCoefficientReplacement.approximationLetter, BudgetedCoefficientReplacement.originalLetter,
      p, b, ps]
    simp_rw [haop, hoop, hk, hfa, hfo]
  rw [he] at h
  exact h

theorem retainedFrameWord_relativeTrace_approximation {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η → η ≤ 1 →
      ∃ ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X],
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) → ∀ U : OrthogonalFrame d,
      ‖retainedFrameWordTraceError Ω ε ha hδ t r τ hτ xs ps U‖ ≤
        η * K * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, D, h⟩ :=
    retainedFrameWord_relativeTrace_approximation_with_C1 ha hδ ε xs hn τ hτ
  refine ⟨K, hK, D, ?_⟩
  intro η hη hη1
  obtain ⟨ps, _, hb⟩ := h η hη hη1
  exact ⟨ps, hb⟩

end HighDimensionalNeumannPolya
