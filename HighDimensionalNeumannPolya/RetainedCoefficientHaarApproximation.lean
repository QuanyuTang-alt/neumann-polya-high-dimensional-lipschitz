module

public import HighDimensionalNeumannPolya.FrameScalarTraceMeasurability

/-!
The literal retained coefficient replacement error is Haar integrable.
Its integral of absolute value and its averaged complex trace are both
bounded by eta K B, with K and the dimension threshold preceding eta.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial ContDiff InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def retainedCoefficientTraceError (Ω : Opens (Point d)) (ε : ℝ≥0) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (t R : ℝ) (r : Point d)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (τ : ℝ≥0) (hτ : 0 < τ)
    (k : RadialKernelKind) (bs : List SourceFrameCompactLetter)
    (q w : ℝ[X]) (U : OrthogonalFrame d) : ℂ :=
  sourceFrameCoefficientRelativeTrace Ω 0 τ hτ ε r
      (retainedCoefficientAnchor u k bs) (retainedSeparatedFrameSymbol ε t r q w u α θ U) bs U -
    sourceFrameCoefficientRelativeTrace Ω 0 τ hτ ε r
      (retainedCoefficientAnchor u k bs)
      (retainedOriginalFrameSymbol ε ha hδ t R r z u α θ U) bs U

theorem retainedCoefficientTraceError_aestronglyMeasurable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (ε : ℝ≥0) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (t R : ℝ) (r : Point d)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (τ : ℝ≥0) (hτ : 0 < τ)
    (k : RadialKernelKind) (b : SourceFrameCompactLetter) (bs : List SourceFrameCompactLetter)
    (q w : ℝ[X]) :
    AEStronglyMeasurable
      (retainedCoefficientTraceError Ω ε ha hδ t R r z u α θ τ hτ k (b :: bs) q w)
      (frameAverage d) := by
  have hsep := sourceFrameCoefficientRelativeTrace_aestronglyMeasurable Ω hfinite 0 hτ ε r
    (retainedCoefficientAnchor u k (b :: bs)) b bs
    (fun U => retainedSeparatedFrameSymbol ε t r q w u α θ U)
    (frameCompactScalarSymbol_weaklyMeasurable ε t r _ _ _)
    (frameCompactScalarSymbol_joint_measurable ε t r _ _ _)
    (retainedSeparatedFrameSymbol_anchor ε t r q w u α θ k (b :: bs))
  have horig := sourceFrameCoefficientRelativeTrace_aestronglyMeasurable Ω hfinite 0 hτ ε r
    (retainedCoefficientAnchor u k (b :: bs)) b bs
    (fun U => retainedOriginalFrameSymbol ε ha hδ t R r z u α θ U)
    (frameCompactScalarSymbol_weaklyMeasurable ε t r _ _ _)
    (frameCompactScalarSymbol_joint_measurable ε t r _ _ _)
    (retainedOriginalFrameSymbol_anchor ε ha hδ t R r z u α θ k (b :: bs))
  exact hsep.sub horig

theorem retainedCoefficient_haar_relativeTrace_approximation {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0) (R : ℝ)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (τ : ℝ≥0) (hτ : 0 < τ)
    (k : RadialKernelKind) (b : SourceFrameCompactLetter) (bs : List SourceFrameCompactLetter) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η → ∃ q w : ℝ[X],
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, δ ≤ t → ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      let error := retainedCoefficientTraceError Ω ε ha hδ t R r z u α θ τ hτ k (b :: bs) q w
      Integrable error (frameAverage d) ∧
        (∫ U, ‖error U‖ ∂frameAverage d) ≤ η * K * relativeHeatMass Ω hfinite ∧
          ‖∫ U, error U ∂frameAverage d‖ ≤ η * K * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, d₀, happrox⟩ :=
    retainedCoefficient_relativeTrace_approximation ha hδ ε R z u α θ τ hτ k b bs
  refine ⟨K, hK, d₀, ?_⟩
  intro η hη
  obtain ⟨q, w, hpoint⟩ := happrox η hη
  refine ⟨q, w, ?_⟩
  intro d hd Ω hfinite hpos t hδt r hr
  let error := retainedCoefficientTraceError Ω ε ha hδ t R r z u α θ τ hτ k (b :: bs) q w
  have hn : ∀ U, ‖error U‖ ≤ η * K * relativeHeatMass Ω hfinite :=
    hpoint d hd Ω hfinite hpos t hδt r hr
  have hm := retainedCoefficientTraceError_aestronglyMeasurable Ω hfinite
    ε ha hδ t R r z u α θ τ hτ k b bs q w
  have hi : Integrable error (frameAverage d) :=
    (integrable_const (η * K * relativeHeatMass Ω hfinite)).mono' hm
      (Filter.Eventually.of_forall hn)
  have h := integral_mono hi.norm (integrable_const _) hn
  have hb : (∫ U, ‖error U‖ ∂frameAverage d) ≤ η * K * relativeHeatMass Ω hfinite := by
    simpa only [integral_const, probReal_univ, one_smul] using h
  exact ⟨hi, hb, (norm_integral_le_integral_norm error).trans hb⟩

end HighDimensionalNeumannPolya
