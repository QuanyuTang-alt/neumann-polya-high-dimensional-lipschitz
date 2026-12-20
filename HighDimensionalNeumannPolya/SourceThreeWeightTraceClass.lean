module

public import HighDimensionalNeumannPolya.SourceThreeWeightLinearTrace
public import HighDimensionalNeumannPolya.OriginalSquareOperatorClass
public import HighDimensionalNeumannPolya.WeightedResolventTrace

/-!
Trace class and literal cyclic normalization of the complete actual
source numerator. Both directions of a supported localized source
multiplier are Hilbert--Schmidt, including at nonreal parameters.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem source_positionLocalized_isHilbertSchmidt {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a : SupportedComplexSourceFactor ε t d) :
    IsHilbertSchmidt (a.symbol.operator volume * positionProjection Ω) :=
  frozenSupported_positionLocalized_isHilbertSchmidt Ω hfinite ε (t + 1) a.symbol
    (complexSourceBoundedSymbol_frozenSupported a.factor.smooth a.source)

theorem source_positionReverseLocalized_isHilbertSchmidt {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a : SupportedComplexSourceFactor ε t d) :
    IsHilbertSchmidt (positionProjection Ω * a.symbol.operator volume) := by
  have h := (source_positionLocalized_isHilbertSchmidt Ω hfinite a.conjugate).adjoint
  rw [a.conjugate_operator] at h
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, (positionProjection_selfAdjoint Ω).adjoint_eq] using h

theorem source_single_projection_trace {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a b : SupportedComplexSourceFactor ε t d) :
    IsTraceClass (a.symbol.operator volume * positionProjection Ω * b.symbol.operator volume) ∧
      operatorTrace (a.symbol.operator volume * positionProjection Ω * b.symbol.operator volume) =
        operatorTrace (sourceProjectionWord Ω [b.mul a]) := by
  let P := positionProjection Ω
  let U := a.symbol.operator volume
  let V := b.symbol.operator volume
  have hU := source_positionLocalized_isHilbertSchmidt Ω hfinite a
  have hV := source_positionReverseLocalized_isHilbertSchmidt Ω hfinite b
  have he : (U * P) * (P * V) = U * P * V := by
    rw [← mul_assoc, mul_assoc U P P, positionProjection_idempotent]
  have hTC : IsTraceClass (U * P * V) := he ▸ hilbertSchmidt_mul_isTraceClass hU hV
  have htrace := operatorTrace_hilbertSchmidt_mul_cyclic hU hV
  change operatorTrace ((U * P) * (P * V)) = operatorTrace ((P * V) * (U * P)) at htrace
  rw [he] at htrace
  have hb : sourceProjectionWord Ω [b.mul a] = P * V * U * P := by
    change P * (b.mul a).symbol.operator volume * P = _
    rw [b.mul_operator a]
    simp only [mul_assoc]
    rfl
  refine ⟨hTC, ?_⟩
  rw [hb]
  simpa only [mul_assoc] using htrace

theorem source_cubic_projection_trace {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a h : SupportedComplexSourceFactor ε t d) :
    IsTraceClass (a.symbol.operator volume * positionProjection Ω * h.symbol.operator volume *
      positionProjection Ω * a.symbol.operator volume) ∧
      operatorTrace (a.symbol.operator volume * positionProjection Ω * h.symbol.operator volume *
        positionProjection Ω * a.symbol.operator volume) =
          operatorTrace (sourceProjectionWord Ω [h, a.mul a]) := by
  let P := positionProjection Ω
  let U := a.symbol.operator volume
  let K := h.symbol.operator volume
  have hU := source_positionLocalized_isHilbertSchmidt Ω hfinite a
  have hK := (source_positionReverseLocalized_isHilbertSchmidt Ω hfinite a).comp_left K
  have hTC : IsTraceClass (U * P * K * P * U) := by
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hilbertSchmidt_mul_isTraceClass hU hK
  have hC : IsTraceClass (K * P * U * U * P) := by
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hilbertSchmidt_mul_isTraceClass hK hU
  have htrace := operatorTrace_hilbertSchmidt_mul_cyclic hU hK
  change operatorTrace ((U * P) * (K * (P * U))) =
    operatorTrace ((K * (P * U)) * (U * P)) at htrace
  have hrotate := operatorTrace_cyclic hC P
  change operatorTrace (P * (K * P * U * U * P)) =
    operatorTrace (K * P * U * U * P * P) at hrotate
  rw [mul_assoc (K * P * U * U), positionProjection_idempotent] at hrotate
  have hb : sourceProjectionWord Ω [h, a.mul a] = P * K * P * U * U * P := by
    change P * K * (P * (a.mul a).symbol.operator volume * P) = _
    rw [a.mul_operator a]
    simp only [mul_assoc]
    rfl
  refine ⟨hTC, ?_⟩
  calc
    _ = operatorTrace (K * P * U * U * P) := by simpa only [mul_assoc] using htrace
    _ = operatorTrace (sourceProjectionWord Ω [h, a.mul a]) := by
      rw [hb]
      simpa only [mul_assoc] using hrotate.symm

theorem sourceThreeWeightNumerator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} (a x h : SupportedComplexSourceFactor ε t d) :
    IsTraceClass (sourceThreeWeightNumerator Ω hτ a x h) := by
  exact (((source_single_projection_trace Ω hfinite x a).1.add
    (source_single_projection_trace Ω hfinite a x).1).sub
      (source_cubic_projection_trace Ω hfinite a h).1).add
        (complexSourcePositionOperator_trace_zero Ω hfinite hτ
          a.factor.smooth a.factor.smooth a.source a.source .square).1

theorem sourceThreeWeightNumerator_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} (a x h : SupportedComplexSourceFactor ε t d) :
    operatorTrace (sourceThreeWeightNumerator Ω hτ a x h) =
      operatorTrace (sourceProjectionWord Ω [a.mul x]) +
        operatorTrace (sourceProjectionWord Ω [x.mul a]) -
          operatorTrace (sourceProjectionWord Ω [h, a.mul a]) := by
  have h₁ := source_single_projection_trace Ω hfinite x a
  have h₂ := source_single_projection_trace Ω hfinite a x
  have h₃ := source_cubic_projection_trace Ω hfinite a h
  have hS := complexSourcePositionOperator_trace_zero Ω hfinite hτ
    a.factor.smooth a.factor.smooth a.source a.source .square
  unfold sourceThreeWeightNumerator threeWeightNumerator
  rw [operatorTrace_add ((h₁.1.add h₂.1).sub h₃.1) hS.1,
    operatorTrace_sub_traceClass (h₁.1.add h₂.1) h₃.1, operatorTrace_add h₁.1 h₂.1,
    h₁.2, h₂.2, h₃.2, hS.2, add_zero]

end HighDimensionalNeumannPolya
