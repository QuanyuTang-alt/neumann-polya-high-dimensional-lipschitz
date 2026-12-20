module

public import HighDimensionalNeumannPolya.SourceSupportedDiagonalIdentification

/-! Actual support of both complete spatial-cutoff interpolation paths. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem radialSourceMaskSymbol_mul_cutoffDisplacementChange
    (hf : SpatialCutoffAdmissible Ω L α f) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    (radialSourceMaskSymbol ε a t).operator volume *
      originalCutoffDisplacementChange hf ε ha ht =
        originalCutoffDisplacementChange hf ε ha ht :=
  sourceMask_mul_sandwich _ _ _
    (radialSourceMaskSymbol_mul_originalProduct ε ha ht 0 0)

theorem radialSourceMaskSymbol_mul_cutoffOrdinaryChange
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    (radialSourceMaskSymbol ε a t).operator volume *
      originalCutoffOrdinaryChange hf hL ε ha ht =
        originalCutoffOrdinaryChange hf hL ε ha ht := by
  simp only [originalCutoffOrdinaryChange, mul_sub,
    radialSourceMaskSymbol_mul_cutoffNumerator hf hL ε ha ht,
    radialSourceMaskSymbol_mul_originalNumerator Ω ε ha ht,
    radialSourceMaskSymbol_mul_cutoffDisplacementChange hf ε ha ht]

theorem radialSourceMaskSymbol_mul_cutoffFirstSegment
    (hf : SpatialCutoffAdmissible Ω L α f) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (θ : ℝ) :
    (radialSourceMaskSymbol ε a t).operator volume *
      originalCutoffFirstSegment hf ε ha ht θ =
        originalCutoffFirstSegment hf ε ha ht θ := by
  simp only [originalCutoffFirstSegment, mul_add, mul_smul_comm,
    radialSourceMaskSymbol_mul_originalNumerator Ω ε ha ht,
    radialSourceMaskSymbol_mul_cutoffDisplacementChange hf ε ha ht]

theorem radialSourceMaskSymbol_mul_cutoffSecondSegment
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (θ : ℝ) :
    (radialSourceMaskSymbol ε a t).operator volume *
      originalCutoffSecondSegment hf hL ε ha ht θ =
        originalCutoffSecondSegment hf hL ε ha ht θ := by
  simp only [originalCutoffSecondSegment, mul_add, mul_smul_comm,
    radialSourceMaskSymbol_mul_cutoffFirstSegment hf ε ha ht,
    radialSourceMaskSymbol_mul_cutoffOrdinaryChange hf hL ε ha ht]

end HighDimensionalNeumannPolya
