module

public import HighDimensionalNeumannPolya.AdmissibleDenominator
public import HighDimensionalNeumannPolya.AngularCancellation
public import HighDimensionalNeumannPolya.SourceSupportedDiagonalCountNormalization

/-! Real boundary identification for the full cutoff numerator.
The extra radial mask can be removed exactly since the numerator is
supported where the mask equals one. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
variable {a x σ : ℝ} {r : Point d} {j : Fin d}
namespace AngularCountRow
variable (D : AngularCountRow d) (C : GridSource d) (ha : 0 < a) (ht : 0 < t)
  (p : OrdinaryFrozenParameters d ε)

def trial (C : GridSource d) (ε : ℝ≥0) (ha : 0 < a) (ht : 0 < t) :=
  originalCutoffTraceNumerator C.cut C.nonneg C.fin ε ha ht

theorem trial_self :
    IsSelfAdjoint (normalizedRow ht (D.op (trial C ε ha ht).operator) p) := by
  apply IsSelfAdjoint.conjugate_self _ (p.inverse_self ht)
  apply IsSelfAdjoint.conjugate_self _ D.weight_self
  exact finiteDiagonalConjugation_selfAdjoint _ _ _ (fun i _ => D.column_self i)
    (originalCutoffNumerator_selfAdjoint _ _ _ _ _)

theorem masked :
    let V := (radialMaskedSymbol ε a t D.weight).operator volume * (p.inverse ht).operator volume
    V * D.core (trial C ε ha ht).operator * V =
      normalizedRow ht (D.op (trial C ε ha ht).operator) p := by
  let E := (radialSourceMaskSymbol (d:=d) ε a t).operator volume
  let B := D.weight.operator volume
  let W := (p.inverse ht).operator volume
  let N := (trial C ε ha ht).operator
  have h₁ : E * D.core N = D.core N := sourceMask_mul_finiteDiagonal _ _ _ _
    (radialSourceMaskSymbol_mul_cutoffNumerator C.cut C.nonneg ε ha ht)
    (fun i _ => boundedSymbol_operator_mul_comm _ _ _)
  have h₂ : D.core N * E = D.core N := finiteDiagonal_mul_sourceMask _ _ _ _
    (cutoffNumerator_mul_radialSourceMaskSymbol C.cut C.nonneg ε ha ht)
    (fun i _ => boundedSymbol_operator_mul_comm _ _ _)
  have he : E * (B*W) = (B*W) * E := by
    rw [← boundedSymbolMul_operator volume D.weight (p.inverse ht)]
    exact boundedSymbol_operator_mul_comm _ _ _
  dsimp only [radialMaskedSymbol]
  rw [boundedSymbolMul_operator,mul_assoc E,sourceMasked_sandwich_eq E _ _ he h₁ h₂]
  change (B*W)*D.core N*(B*W) = W*(B*D.core N*B)*W
  conv_lhs => lhs; lhs; rw [show B*W=W*B from boundedSymbol_operator_mul_comm _ _ _]
  simp only [mul_assoc]

set_option maxHeartbeats 600000
theorem ordinary_family (hσ : |σ| = 1) (he : p.coords = (l,realCoordinateShift r j σ x)) :
    (ordinaryDiagonalAnalyticFamily (trial C ε ha ht) D.s D.column ε t l r j σ
        D.weight (x:ℂ)).operator =
      normalizedRow ht (D.op (trial C ε ha ht).operator) p := by
  rw [← ordinaryDiagonalAnalyticFamily_radialMask_eq (trial C ε ha ht) ε a t l r j σ
    (radialSourceMaskSymbol_mul_cutoffNumerator C.cut C.nonneg ε ha ht)
    (cutoffNumerator_mul_radialSourceMaskSymbol C.cut C.nonneg ε ha ht)]
  simp only [ordinaryDiagonalAnalyticFamily,TraceOperator.localizedSandwich_operator,
    ordinaryLocalizedAnalyticFamily]
  rw [p.localized ht ha D.weight _ (fun ξ =>
    (compactOriginalOrdinary_apply (originalAnalyticFrequencySet ε t) ε t l r j σ x ξ).trans (p.ordinary hσ he t ξ))]
  exact D.masked C ha ht p

theorem central_family (he : p.coords = (x,r)) :
    (centralDiagonalAnalyticFamily (trial C ε ha ht) D.s D.column ε t r
        D.weight (x:ℂ)).operator =
      normalizedRow ht (D.op (trial C ε ha ht).operator) p := by
  rw [← centralDiagonalAnalyticFamily_radialMask_eq (trial C ε ha ht) ε a t r
    (radialSourceMaskSymbol_mul_cutoffNumerator C.cut C.nonneg ε ha ht)
    (cutoffNumerator_mul_radialSourceMaskSymbol C.cut C.nonneg ε ha ht)]
  simp only [centralDiagonalAnalyticFamily,TraceOperator.localizedSandwich_operator,
    centralLocalizedAnalyticFamily]
  rw [p.localized ht ha D.weight _ (fun ξ =>
    (compactOriginalCentral_apply (originalAnalyticFrequencySet ε t) ε t r x ξ).trans (p.central he t ξ))]
  exact D.masked C ha ht p

end AngularCountRow
end HighDimensionalNeumannPolya
