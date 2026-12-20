module

public import HighDimensionalNeumannPolya.ScalarSourceTrace
public import HighDimensionalNeumannPolya.FrameCompactScalarControl

/-!
The actual finite retained source word and its separated approximation.
The full coefficient, kernel kind and original radial support are retained
at every vertex.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

structure RetainedFrameCoefficient where
  radiusParameter : ℝ
  powers : FixedProductRetainedPowers
  radial : CompactRadialProfile
  angular : CompactSmoothPairProfile
  parameter : CompactSmoothPairProfile
  kind : RadialKernelKind

variable {d : ℕ}

def RetainedFrameCoefficient.originalSymbol (s : RetainedFrameCoefficient) (ε : ℝ≥0)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (t : ℝ) (r : Point d) (U : OrthogonalFrame d) :
    BoundedSymbol (Point d) :=
  retainedOriginalFrameSymbol ε ha hδ t s.radiusParameter r s.powers s.radial s.angular s.parameter U

def RetainedFrameCoefficient.approximationSymbol (s : RetainedFrameCoefficient) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (q w : ℝ[X]) (U : OrthogonalFrame d) : BoundedSymbol (Point d) :=
  retainedSeparatedFrameSymbol ε t r q w s.radial s.angular s.parameter U

def retainedFrameWordTraceError (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (t : ℝ) (r : Point d)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedFrameCoefficient)
    (ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X]) (U : OrthogonalFrame d) : ℂ :=
  scalarSourceRelativeTrace Ω τ hτ xs
      (fun s => s.approximationSymbol ε t r (ps s).1 (ps s).2 U) RetainedFrameCoefficient.kind -
    scalarSourceRelativeTrace Ω τ hτ xs
      (fun s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind

theorem RetainedFrameCoefficient.originalSymbol_cutoff (s : RetainedFrameCoefficient)
    (ε : ℝ≥0) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (t : ℝ) (r : Point d)
    (us : List CompactRadialProfile) (hs : s.radial ∈ us) (U : OrthogonalFrame d) (ξ : Point d) :
    (s.originalSymbol ε ha hδ t r U).symbol ξ * ((radialEndpointCutoff us).symbol 0).symbol ξ =
      (s.originalSymbol ε ha hδ t r U).symbol ξ :=
  frameCompactScalarSymbol_radialEndpointCutoff ε t r s.radial s.angular s.parameter
    _ _ _ _ us hs U ξ

theorem RetainedFrameCoefficient.approximationSymbol_cutoff (s : RetainedFrameCoefficient)
    (ε : ℝ≥0) (t : ℝ) (r : Point d) (q w : ℝ[X])
    (us : List CompactRadialProfile) (hs : s.radial ∈ us) (U : OrthogonalFrame d) (ξ : Point d) :
    (s.approximationSymbol ε t r q w U).symbol ξ * ((radialEndpointCutoff us).symbol 0).symbol ξ =
      (s.approximationSymbol ε t r q w U).symbol ξ :=
  frameCompactScalarSymbol_radialEndpointCutoff ε t r s.radial s.angular s.parameter
    _ _ _ _ us hs U ξ

theorem retainedFrameWordTraceError_aestronglyMeasurable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞)) (ε : ℝ≥0)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (t : ℝ) (r : Point d)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedFrameCoefficient) (hn : 2 ≤ xs.length)
    (ps : RetainedFrameCoefficient → ℝ[X] × ℝ[X]) :
    AEStronglyMeasurable (retainedFrameWordTraceError Ω ε ha hδ t r τ hτ xs ps) (frameAverage d) := by
  let us := xs.map RetainedFrameCoefficient.radial
  let C := radialEndpointCutoff us
  have hs (s) (hs : s ∈ xs) : s.radial ∈ us := List.mem_map.mpr ⟨s, hs, rfl⟩
  have ho := scalarSourceRelativeTrace_aestronglyMeasurable Ω hfinite 0 τ hτ C xs hn
    (fun U s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind
    (fun _ _ => frameCompactScalarSymbol_weaklyMeasurable ε t r _ _ _)
    (fun _ _ => frameCompactScalarSymbol_joint_measurable ε t r _ _ _)
    (fun U s hsm ξ => by
      rw [mul_comm]
      exact s.originalSymbol_cutoff ε ha hδ t r us (hs s hsm) U ξ)
  have hg := scalarSourceRelativeTrace_aestronglyMeasurable Ω hfinite 0 τ hτ C xs hn
    (fun U s => s.approximationSymbol ε t r (ps s).1 (ps s).2 U) RetainedFrameCoefficient.kind
    (fun _ _ => frameCompactScalarSymbol_weaklyMeasurable ε t r _ _ _)
    (fun _ _ => frameCompactScalarSymbol_joint_measurable ε t r _ _ _)
    (fun U s hsm ξ => by
      rw [mul_comm]
      exact s.approximationSymbol_cutoff ε t r (ps s).1 (ps s).2 us (hs s hsm) U ξ)
  exact hg.sub ho

end HighDimensionalNeumannPolya
