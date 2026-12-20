module

public import HighDimensionalNeumannPolya.FrozenSeparatedGaussianTrace
public import HighDimensionalNeumannPolya.RetainedFullAngularApproximation

/-!
The full original retained Haar trace is close to the actual Gaussian
integral of its frozen polynomial coefficient approximation. The very
same coefficient polynomials occur in the finite mixing theorem and
in this integral. Removal of those approximations is a separate step.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem retainedFullSourceGaussianTrace_eq_frozenApproximation (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X]) :
    Integrable (fun y => scalarSourceRelativeTrace Ω τ hτ xs
      (fun s => s.frozenApproximationSymbol ε t r y (ps s).1 (ps s).2)
      RetainedFrameCoefficient.kind) (relativeGaussian d) ∧
    separatedFullSourceGaussianTrace Ω ε t r τ hτ
      (xs.map (fun s => s.separatedGroup (ps s))) =
      ∫ y, scalarSourceRelativeTrace Ω τ hτ xs
        (fun s => s.frozenApproximationSymbol ε t r y (ps s).1 (ps s).2)
        RetainedFrameCoefficient.kind ∂relativeGaussian d := by
  let gs := xs.map (fun s => s.separatedGroup (ps s))
  have hgs : 2 ≤ gs.length := by rw [List.length_map]; exact hn
  have h := separatedFullSourceGaussianTrace_eq_actualFrozenIntegral Ω hfinite ε t r τ hτ gs hgs
  have he (y : Point d) :
      scalarSourceRelativeTrace Ω τ hτ gs
        (fun g => separatedFrozenSumSymbol g.profiles ε t r y) SeparatedSourceGroup.kind =
      scalarSourceRelativeTrace Ω τ hτ xs
        (fun s => s.frozenApproximationSymbol ε t r y (ps s).1 (ps s).2)
        RetainedFrameCoefficient.kind := by
    rw [scalarSourceRelativeTrace_map]
    apply scalarSourceRelativeTrace_symbols_congr
    intro s _ ξ
    exact (frozenRetainedApproximationSymbol_eq_separatedFrozenSumSymbol ε t r y
      (ps s).1 (ps s).2 s.radial s.angular s.parameter ξ).symm
  refine ⟨h.1.congr (Filter.Eventually.of_forall he), ?_⟩
  exact h.2.trans (integral_congr_ae (Filter.Eventually.of_forall he))

theorem retainedFullWord_angular_frozenGaussian_approximation_with_C1 {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    ∃ ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X],
      (∀ s, retainedCoefficientC1Error a δ s.radiusParameter s.powers
        s.radial s.angular s.parameter (ps s).1 (ps s).2 ζ) ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      let original (U : OrthogonalFrame d) :=
        scalarSourceRelativeTrace Ω τ hτ xs
          (fun s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind
      let frozen (y : Point d) :=
        scalarSourceRelativeTrace Ω τ hτ xs
          (fun s => s.frozenApproximationSymbol ε t r y (ps s).1 (ps s).2)
          RetainedFrameCoefficient.kind
      Integrable original (frameAverage d) ∧
        Integrable frozen (relativeGaussian d) ∧
        ‖(∫ U, original U ∂frameAverage d) - (∫ y, frozen y ∂relativeGaussian d)‖ ≤
          η * relativeHeatMass Ω hfinite := by
  obtain ⟨ps, hC1, D, hD⟩ :=
    retainedFullWord_angular_finiteGaussian_approximation_with_C1 ha hδ ε xs hn τ hτ hη hζ
  refine ⟨ps, hC1, D, ?_⟩
  intro d hd Ω hfinite hpos t r hr
  have h := hD d hd Ω hfinite hpos t r hr
  have hg := retainedFullSourceGaussianTrace_eq_frozenApproximation Ω hfinite ε t r τ hτ xs hn ps
  exact ⟨h.1, hg.1, hg.2 ▸ h.2⟩

theorem retainedFullWord_angular_frozenGaussian_approximation {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0)
    (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X], ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      let original (U : OrthogonalFrame d) :=
        scalarSourceRelativeTrace Ω τ hτ xs
          (fun s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind
      let frozen (y : Point d) :=
        scalarSourceRelativeTrace Ω τ hτ xs
          (fun s => s.frozenApproximationSymbol ε t r y (ps s).1 (ps s).2)
          RetainedFrameCoefficient.kind
      Integrable original (frameAverage d) ∧
        Integrable frozen (relativeGaussian d) ∧
        ‖(∫ U, original U ∂frameAverage d) - (∫ y, frozen y ∂relativeGaussian d)‖ ≤
          η * relativeHeatMass Ω hfinite := by
  obtain ⟨ps, _, D, hb⟩ :=
    retainedFullWord_angular_frozenGaussian_approximation_with_C1 ha hδ ε xs hn τ hτ hη hη
  exact ⟨ps, D, hb⟩

end HighDimensionalNeumannPolya
