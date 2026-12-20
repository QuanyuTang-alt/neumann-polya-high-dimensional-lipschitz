module

public import HighDimensionalNeumannPolya.SourceFrameCompactWords

/-!
The finite angular movement estimate expressed as the difference of
two genuine trace-class cyclic words, before and after moving the
angular multiplier. This is the same-frame error used in freezing
angular weights; it does not assert the scalar radial transport law.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem frameCompactAngularMovement_difference_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (before as after : List FrameCompactEdge) (hne : as ≠ []) {v t T : ℝ}
    (hs : ∀ b ∈ before ++ as ++ after, b.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let C := finiteFrameCompactAngularMovementConstant ε L T τ hτ before as after
    let X := fun U : OrthogonalFrame d =>
      frameCompactWordOperator Ω v τ hτ ε r before U *
        (frameAngularSymbol ε r a U).operator volume *
          frameCompactWordOperator Ω v τ hτ ε r as U *
            frameCompactWordOperator Ω v τ hτ ε r after U
    let Y := fun U : OrthogonalFrame d =>
      frameCompactWordOperator Ω v τ hτ ε r before U *
        frameCompactWordOperator Ω v τ hτ ε r as U *
          (frameAngularSymbol ε r a U).operator volume *
            frameCompactWordOperator Ω v τ hτ ε r after U
    (∀ U, IsTraceClass (X U) ∧ IsTraceClass (Y U)) ∧
      Integrable (fun U => operatorTrace (X U) - operatorTrace (Y U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (X U) - operatorTrace (Y U)‖ ∂frameAverage d) ≤
        C * relativeHeatMass Ω hfinite / Real.sqrt d := by
  let W := frameCompactWordOperator Ω v τ hτ ε r as
  let X := fun U : OrthogonalFrame d =>
    frameCompactWordOperator Ω v τ hτ ε r before U *
      (frameAngularSymbol ε r a U).operator volume * W U *
        frameCompactWordOperator Ω v τ hτ ε r after U
  let Y := fun U : OrthogonalFrame d =>
    frameCompactWordOperator Ω v τ hτ ε r before U * W U *
      (frameAngularSymbol ε r a U).operator volume *
        frameCompactWordOperator Ω v τ hτ ε r after U
  let D := fun U : OrthogonalFrame d =>
    frameCompactWordOperator Ω v τ hτ ε r before U *
      multiplierCommutator (frameAngularSymbol ε r a U) (W U) *
        frameCompactWordOperator Ω v τ hτ ε r after U
  have hW (U : OrthogonalFrame d) : IsTraceClass (W U) :=
    frameCompactWord_isTraceClass Ω hfinite as hne (by
      intro b hb
      exact hs b (List.mem_append_left _ (List.mem_append_right _ hb))) hτ ε r U
  have hXY (U : OrthogonalFrame d) : IsTraceClass (X U) ∧ IsTraceClass (Y U) :=
    ⟨((hW U).comp_left _).comp_right _,
      (((hW U).comp_left _).comp_right _).comp_right _⟩
  have he (U : OrthogonalFrame d) : D U = X U - Y U := by
    dsimp only [D, X, Y, multiplierCommutator]
    rw [mul_sub, sub_mul]
    simp only [← ContinuousLinearMap.mul_def, mul_assoc]
  have htrace (U : OrthogonalFrame d) :
      operatorTrace (D U) = operatorTrace (X U) - operatorTrace (Y U) := by
    rw [he]
    exact operatorTrace_sub (hXY U).1 (hXY U).2
  have h := finiteFrameCompactAngularMovement_trace_le Ω hfinite hpos hd ε r a ha hr
    before as after hs ht htT hp hτ
  refine ⟨hXY, ?_, ?_⟩
  · exact h.2.1.congr (Filter.Eventually.of_forall htrace)
  · change (∫ U, ‖operatorTrace (X U) - operatorTrace (Y U)‖ ∂frameAverage d) ≤ _
    simp_rw [← htrace]
    exact h.2.2.2

end HighDimensionalNeumannPolya
