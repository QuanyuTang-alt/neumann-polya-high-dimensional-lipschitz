module

public import HighDimensionalNeumannPolya.PositionProjection

/-!
The adjoint of inclusion of the band-limited coefficient space is the
actual frequency-ball truncation. This identifies Gram compression
pointwise, including its zero extension outside the ball.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def frequencyBallSymbol (R : ℝ≥0) : BoundedSymbol (Point d) :=
  truncateSymbol R (fun _ => (1 : ℂ)) measurable_const 1 (fun _ _ => by simp)

def frequencyProjection (R : ℝ≥0) : FreeL2 d →L[ℂ] frequencySpace (d := d) R :=
  ((frequencyBallSymbol R).operator volume).codRestrict (frequencySpace R)
    (fun f => truncateSymbol_support R (fun _ => (1 : ℂ)) measurable_const 1
      (fun _ _ => by simp) f)

theorem frequencyProjection_coeFn (R : ℝ≥0) (g : FreeL2 d) :
    (frequencyProjection R g).val =ᵐ[volume]
      (Metric.closedBall 0 (R : ℝ)).indicator (g : Point d → ℂ) := by
  filter_upwards [(frequencyBallSymbol R).operator_coeFn volume g] with ξ hξ
  change (frequencyBallSymbol R).operator volume g ξ = _
  rw [hξ]
  by_cases h : ξ ∈ Metric.closedBall 0 (R : ℝ) <;>
    simp [frequencyBallSymbol, truncateSymbol, h]

theorem inner_frequencyProjection (R : ℝ≥0)
    (f : frequencySpace (d := d) R) (g : FreeL2 d) :
    ⟪f, frequencyProjection R g⟫_ℂ = ⟪f.val, g⟫_ℂ := by
  change ⟪f.val, (frequencyProjection R g).val⟫_ℂ = _
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [frequencyProjection_coeFn R g, frequencySpace_hasSupport f]
    with ξ hg hf
  rw [hg]
  by_cases h : ξ ∈ Metric.closedBall 0 (R : ℝ)
  · simp [h]
  · have hn : (R : ℝ) < ‖ξ‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using h
    simp [h, hf hn]

theorem adjoint_coefficientInclusion (R : ℝ≥0) :
    (coefficientInclusion (d := d) R).adjoint = frequencyProjection R := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  calc
    _ = ⟪f.val, g⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = _ := (inner_frequencyProjection R f g).symm

theorem coefficientGram_eq_projection (Ω : Opens (Point d)) (R : ℝ≥0) :
    FrozenTrial.gram (coefficientRestriction Ω R) =
      (frequencyProjection R).comp ((positionProjection Ω).comp (coefficientInclusion R)) := by
  rw [coefficientGram_eq_compression, adjoint_coefficientInclusion]

end HighDimensionalNeumannPolya.ComplexNeumann
