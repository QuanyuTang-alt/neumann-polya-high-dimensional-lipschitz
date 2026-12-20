module

public import HighDimensionalNeumannPolya.FrozenScalarControl
public import HighDimensionalNeumannPolya.RetainedFullSourceApproximation

/-!
Actual frozen retained words accept the very same coefficient polynomial
collection and its global scalar C1 certificate. The error is uniformly
small on the relative heat scale and is genuinely Gaussian integrable.
No second polynomial collection is chosen in these estimates.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def frozenRetainedWordTraceError (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (t : ℝ) (r y : Point d)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedFrameCoefficient)
    (ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X]) : ℂ :=
  scalarSourceRelativeTrace Ω τ hτ xs
      (fun s => s.frozenApproximationSymbol ε t r y (ps s).1 (ps s).2)
      RetainedFrameCoefficient.kind -
    scalarSourceRelativeTrace Ω τ hτ xs
      (fun s => s.frozenOriginalSymbol ε ha hδ t r y) RetainedFrameCoefficient.kind

set_option maxHeartbeats 1600000 in
theorem frozenRetainedWord_relativeTrace_approximation {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η → η ≤ 1 →
      ∀ ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X],
      (∀ s, retainedCoefficientC1Error a δ s.radiusParameter s.powers
        s.radial s.angular s.parameter (ps s).1 (ps s).2 η) →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → ∀ ε : ℝ≥0, ∀ t : ℝ, ∀ r y : Point d,
      ‖frozenRetainedWordTraceError Ω ε ha hδ t r y τ hτ xs ps‖ ≤
        η * K * relativeHeatMass Ω hfinite := by
  have hchoices (s : RetainedFrameCoefficient) := retainedFrozenCoefficient_uniform_control ha hδ s
  choose M ns hcontrols using hchoices
  let D (s : RetainedFrameCoefficient) : ℝ≥0 :=
    ⟨Real.sqrt (frozenScalarHeatConstant s.radial.radius), Real.sqrt_nonneg _⟩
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
  intro η hη hη1 ps hps d hd Ω hfinite hpos ε t r y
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
    hcontrols s.val η hη1 (ps s.val).1 (ps s.val).2 (hps s.val)
      d (hns s.val s.property) Ω hfinite hpos ε t r y
  let p (s : {s : RetainedFrameCoefficient // s ∈ xs}) : BudgetedCoefficientReplacement d :=
    ⟨s.val.frozenOriginalSymbol ε ha hδ t r y,
      s.val.frozenApproximationSymbol ε t r y (ps s.val).1 (ps s.val).2, b s.val,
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
    exact ⟨s.val.frozenOriginalSymbol_cutoff ε ha hδ t r y (A :: us)
      (List.mem_cons_of_mem A (hsus s)) ξ,
      s.val.frozenApproximationSymbol_cutoff ε t r y (ps s.val).1 (ps s.val).2 (A :: us)
        (List.mem_cons_of_mem A (hsus s)) ξ⟩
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
    change ((s.val.frozenApproximationSymbol ε t r y (ps s.val).1 (ps s.val).2).symbol ξ -
      (s.val.frozenOriginalSymbol ε ha hδ t r y).symbol ξ) * (A.symbol 0).symbol ξ = _
    rw [mul_comm, mul_sub,
      s.val.frozenOriginalSymbol_cutoff ε ha hδ t r y us (hsus s) ξ,
      s.val.frozenApproximationSymbol_cutoff ε t r y (ps s.val).1 (ps s.val).2 us (hsus s) ξ]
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
      frozenRetainedWordTraceError Ω ε ha hδ t r y τ hτ xs ps := by
    simp only [as, List.map_map, Function.comp_def]
    rw [budgetedSourceRelativeTrace_eq_scalar, budgetedSourceRelativeTrace_eq_scalar]
    simp only [p, b, BudgetedCoefficientReplacement.approximationLetter,
      BudgetedCoefficientReplacement.originalLetter]
    have hmap : xs.attach.map Subtype.val = xs := by
      simpa only [id_eq, List.map_id] using (List.attach_map_val (l := xs) (f := id))
    rw [← scalarSourceRelativeTrace_map Ω τ hτ xs.attach Subtype.val
      (fun s => s.frozenApproximationSymbol ε t r y (ps s).1 (ps s).2)
      RetainedFrameCoefficient.kind,
      ← scalarSourceRelativeTrace_map Ω τ hτ xs.attach Subtype.val
        (fun s => s.frozenOriginalSymbol ε ha hδ t r y) RetainedFrameCoefficient.kind,
      hmap]
    rfl
  rw [he] at h
  exact h

theorem frozenRetainedWord_gaussian_relativeTrace_approximation {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η → η ≤ 1 →
      ∀ ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X],
      (∀ s, retainedCoefficientC1Error a δ s.radiusParameter s.powers
        s.radial s.angular s.parameter (ps s).1 (ps s).2 η) →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → ∀ ε : ℝ≥0, ∀ t : ℝ, ∀ r : Point d,
      let error := fun y => frozenRetainedWordTraceError Ω ε ha hδ t r y τ hτ xs ps
      (∀ y, ‖error y‖ ≤ η * K * relativeHeatMass Ω hfinite) ∧
        Integrable error (relativeGaussian d) ∧
        (∫ y, ‖error y‖ ∂relativeGaussian d) ≤ η * K * relativeHeatMass Ω hfinite ∧
        ‖∫ y, error y ∂relativeGaussian d‖ ≤ η * K * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, D, hD⟩ := frozenRetainedWord_relativeTrace_approximation ha hδ xs hn τ hτ
  refine ⟨K, hK, D, ?_⟩
  intro η hη hη1 ps hps d hd Ω hfinite hpos ε t r
  let error := fun y => frozenRetainedWordTraceError Ω ε ha hδ t r y τ hτ xs ps
  have hp : ∀ y, ‖error y‖ ≤ η * K * relativeHeatMass Ω hfinite :=
    hD η hη hη1 ps hps d hd Ω hfinite hpos ε t r
  have hm := frozenRetainedWord_error_aestronglyMeasurable Ω hfinite ε ha hδ t r τ hτ xs hn ps
  have hi : Integrable error (relativeGaussian d) :=
    (integrable_const (η * K * relativeHeatMass Ω hfinite)).mono' hm
      (Filter.Eventually.of_forall hp)
  have h := integral_mono hi.norm (integrable_const _) hp
  have hb : (∫ y, ‖error y‖ ∂relativeGaussian d) ≤ η * K * relativeHeatMass Ω hfinite := by
    simpa only [integral_const, probReal_univ, one_smul] using h
  exact ⟨hp, hi, hb, (norm_integral_le_integral_norm error).trans hb⟩

end HighDimensionalNeumannPolya
