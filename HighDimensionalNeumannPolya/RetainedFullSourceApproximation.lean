module

public import HighDimensionalNeumannPolya.SeparatedFullSourceExpansion
public import HighDimensionalNeumannPolya.RetainedFrameWordHaarApproximation

/-!
The actual full retained word is approximated by the finite Cartesian
sum of separated source traces. The same constant and dimension
threshold are fixed before the accuracy and all polynomial choices.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {α β : Type*} {d : ℕ}

theorem scalarSourceRelativeTrace_map (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List α) (g : α → β) (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind) :
    scalarSourceRelativeTrace Ω τ hτ (xs.map g) f k =
      scalarSourceRelativeTrace Ω τ hτ xs (fun x => f (g x)) (fun x => k (g x)) := by
  simp only [scalarSourceRelativeTrace, scalarSourceWordOperator, scalarSourceFreeValue,
    List.map_map, Function.comp_def]

theorem scalarSourceRelativeTrace_symbols_congr (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List α)
    (f g : α → BoundedSymbol (Point d)) (k : α → RadialKernelKind)
    (h : ∀ x ∈ xs, ∀ ξ, (f x).symbol ξ = (g x).symbol ξ) :
    scalarSourceRelativeTrace Ω τ hτ xs f k =
      scalarSourceRelativeTrace Ω τ hτ xs g k := by
  have ho : xs.map (fun x => (f x).operator volume * (k x).operator Ω τ hτ) =
      xs.map (fun x => (g x).operator volume * (k x).operator Ω τ hτ) := by
    apply List.map_congr_left
    intro x hx
    rw [BoundedSymbol.operator_eq_of_symbol_eq (f x) volume (g x) (h x hx)]
  have hf (ξ : Point d) : xs.map (fun x => (f x).symbol ξ) =
      xs.map (fun x => (g x).symbol ξ) :=
    List.map_congr_left (fun x hx => h x hx ξ)
  unfold scalarSourceRelativeTrace scalarSourceWordOperator scalarSourceFreeValue
  rw [ho]
  simp_rw [hf]

def RetainedFrameCoefficient.separatedGroup (s : RetainedFrameCoefficient)
    (p : ℝ[X] × ℝ[X]) : SeparatedSourceGroup :=
  ⟨separatedPolynomialProfiles (retainedSeparatedPolynomial p.1 p.2)
    s.radial s.angular s.parameter, s.kind⟩

def retainedFullSourceChoices (xs : List RetainedFrameCoefficient)
    (ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X]) : List (List SeparatedSourceCoefficient) :=
  separatedFullSourceChoices (xs.map (fun s => s.separatedGroup (ps s)))

def retainedFullSourceRelativeTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List RetainedFrameCoefficient)
    (ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X]) (U : OrthogonalFrame d) : ℂ :=
  ((retainedFullSourceChoices xs ps).map (fun ys => separatedSourceParameter ys t r *
    sourceFrameRelativeTrace Ω 0 τ hτ ε r (separatedSourceLetters ys) U)).sum

theorem retainedFullSourceRelativeTrace_eq_approximation (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X]) (U : OrthogonalFrame d) :
    retainedFullSourceRelativeTrace Ω ε t r τ hτ xs ps U =
      scalarSourceRelativeTrace Ω τ hτ xs
        (fun s => s.approximationSymbol ε t r (ps s).1 (ps s).2 U)
          RetainedFrameCoefficient.kind := by
  have hg : 2 ≤ (xs.map (fun s => s.separatedGroup (ps s))).length := by
    rw [List.length_map]
    exact hn
  rw [retainedFullSourceRelativeTrace, retainedFullSourceChoices,
    ← separatedFullSourceChoices_relativeTrace Ω hfinite ε t r τ hτ _ hg U,
    scalarSourceRelativeTrace_map]
  apply scalarSourceRelativeTrace_symbols_congr
  intro s _ ξ
  change (separatedFrameSumSymbol
    (separatedPolynomialProfiles (retainedSeparatedPolynomial (ps s).1 (ps s).2)
      s.radial s.angular s.parameter) ε t r U).symbol ξ =
        (retainedSeparatedFrameSymbol ε t r (ps s).1 (ps s).2
          s.radial s.angular s.parameter U).symbol ξ
  rw [separatedFrameSumSymbol_eq_sum, retainedSeparatedFrameSymbol_eq_sum]

theorem retainedFullSourceTraceError_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X]) (U : OrthogonalFrame d) :
    retainedFullSourceRelativeTrace Ω ε t r τ hτ xs ps U -
      scalarSourceRelativeTrace Ω τ hτ xs
        (fun s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind =
      retainedFrameWordTraceError Ω ε ha hδ t r τ hτ xs ps U := by
  rw [retainedFullSourceRelativeTrace_eq_approximation Ω hfinite ε t r τ hτ xs hn]
  rfl

theorem retainedFullSource_haar_relativeTrace_approximation_with_C1 {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η →
      ∃ ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X],
      (∀ s, retainedCoefficientC1Error a δ s.radiusParameter s.powers
        s.radial s.angular s.parameter (ps s).1 (ps s).2 η) ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      let error (U : OrthogonalFrame d) :=
        retainedFullSourceRelativeTrace Ω ε t r τ hτ xs ps U -
          scalarSourceRelativeTrace Ω τ hτ xs
            (fun s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind
      (∀ U, ‖error U‖ ≤ η * K * relativeHeatMass Ω hfinite) ∧
        Integrable error (frameAverage d) ∧
        (∫ U, ‖error U‖ ∂frameAverage d) ≤ η * K * relativeHeatMass Ω hfinite ∧
        ‖∫ U, error U ∂frameAverage d‖ ≤ η * K * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, d₀, happrox⟩ := retainedFrameWord_haar_relativeTrace_approximation_with_C1
    ha hδ ε xs hn τ hτ
  refine ⟨K, hK, d₀, ?_⟩
  intro η hη
  obtain ⟨ps, hC1, hps⟩ := happrox η hη
  refine ⟨ps, hC1, ?_⟩
  intro d hd Ω hfinite hpos t r hr
  have h := hps d hd Ω hfinite hpos t r hr
  dsimp only at h ⊢
  simp_rw [retainedFullSourceTraceError_eq Ω hfinite ε ha hδ t r τ hτ xs hn]
  exact h

theorem retainedFullSource_haar_relativeTrace_approximation {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η →
      ∃ ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X],
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      let error (U : OrthogonalFrame d) :=
        retainedFullSourceRelativeTrace Ω ε t r τ hτ xs ps U -
          scalarSourceRelativeTrace Ω τ hτ xs
            (fun s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind
      (∀ U, ‖error U‖ ≤ η * K * relativeHeatMass Ω hfinite) ∧
        Integrable error (frameAverage d) ∧
        (∫ U, ‖error U‖ ∂frameAverage d) ≤ η * K * relativeHeatMass Ω hfinite ∧
        ‖∫ U, error U ∂frameAverage d‖ ≤ η * K * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, D, h⟩ :=
    retainedFullSource_haar_relativeTrace_approximation_with_C1 ha hδ ε xs hn τ hτ
  refine ⟨K, hK, D, ?_⟩
  intro η hη
  obtain ⟨ps, _, hb⟩ := h η hη
  exact ⟨ps, hb⟩

end HighDimensionalNeumannPolya
