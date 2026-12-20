module

public import HighDimensionalNeumannPolya.RadialAngularPaths

/-!
Cyclic placement of displacement and angular insertions. The
complementary path is the literal suffix followed by the prefix;
no ordering or normalization of projection letters is required.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
theorem operatorTrace_cyclic_insertion {Q : H →L[ℂ] H} (hQ : IsTraceClass Q)
    (Y Z : H →L[ℂ] H) :
    IsTraceClass (Y * Q * Z) ∧ operatorTrace (Y * Q * Z) = operatorTrace (Q * (Z * Y)) := by
  refine ⟨(hQ.comp_left Y).comp_right Z, ?_⟩
  have he₁ := operatorTrace_cyclic (hQ.comp_left Y) Z
  have he₂ := operatorTrace_cyclic hQ (Z * Y)
  calc
    _ = operatorTrace (Z * (Y * Q)) := by
      simpa only [← ContinuousLinearMap.mul_def] using he₁.symm
    _ = operatorTrace ((Z * Y) * Q) := by rw [mul_assoc]
    _ = _ := by simpa only [← ContinuousLinearMap.mul_def] using he₂

variable {d : ℕ}

theorem RadialDisplacementKind.trace_zero (kind : RadialDisplacementKind)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (z w : CompactRadialProfile) {v t : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (kind.operator Ω v t z w τ hτ) ∧
      operatorTrace (kind.operator Ω v t z w τ hτ) = 0 := by
  cases kind with
  | damped => exact radialDampedOperator_trace_zero Ω hfinite z w hz hw hτ
  | square => exact radialSquareOperator_trace_zero Ω hfinite z w hz hw
  | dampedSquare => exact radialDampedSquareOperator_trace_zero Ω hfinite z w hz hw hτ

theorem radialDisplacement_cyclicPath_trace_le (kind : RadialDisplacementKind)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (z w : CompactRadialProfile) (us vs : List RadialPathFactor) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hus : ∀ u ∈ us, u.Enclosed v t) (hvs : ∀ u ∈ vs, u.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let Q := kind.operator Ω v t z w τ hτ
    let Y := radialPathOperator Ω v τ hτ us
    let Z := radialPathOperator Ω v τ hτ vs
    IsTraceClass (Y * Q * Z) ∧
      ‖operatorTrace (Y * Q * Z)‖ ≤
        radialComplementaryPathConstant kind T τ z w (vs ++ us) * relativeHeatMass Ω hfinite := by
  have hs : ∀ u ∈ vs ++ us, u.Enclosed v t := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hvs u hu
    · exact hus u hu
  have h := radialDisplacement_complementaryPath_trace_le kind Ω hfinite hpos hd z w (vs ++ us)
    hz hw hs ht htT hp hτ
  have hc := operatorTrace_cyclic_insertion (kind.trace_zero Ω hfinite z w hz hw hτ).1
    (radialPathOperator Ω v τ hτ us) (radialPathOperator Ω v τ hτ vs)
  refine ⟨hc.1, ?_⟩
  rw [hc.2, ← radialPathOperator_append]
  exact h.2

theorem radialPositionAngular_cyclicPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (us vs : List RadialPathFactor) (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hus : ∀ u ∈ us, u.Enclosed v t) (hvs : ∀ u ∈ vs, u.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let Y := radialPathOperator Ω v τ hτ us
    let Z := radialPathOperator Ω v τ hτ vs
    let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω) *
        (w.symbol v).operator volume
    (∀ U, IsTraceClass (Y * E U * Z)) ∧
      Integrable (fun U => operatorTrace (Y * E U * Z)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (Y * E U * Z)‖ ∂frameAverage d) ≤
        radialAngularComplementaryPathConstant ε L T τ z w (vs ++ us) *
          relativeHeatMass Ω hfinite / Real.sqrt d := by
  let Y := radialPathOperator Ω v τ hτ us
  let Z := radialPathOperator Ω v τ hτ vs
  let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω) *
      (w.symbol v).operator volume
  have hs : ∀ u ∈ vs ++ us, u.Enclosed v t := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hvs u hu
    · exact hus u hu
  have h := radialPositionAngular_complementaryPath_trace_le Ω hfinite hpos hd ε r a ha hr
    (vs ++ us) z w hz hw hs ht htT hp hτ
  have hE (U : OrthogonalFrame d) : IsTraceClass (E U) :=
    (radialPositionAngular_trace_zero_of_support Ω hfinite z w _
      (z.physical_supported hz) (w.physical_supported hw)).1
  have hc (U : OrthogonalFrame d) :
      operatorTrace (Y * E U * Z) = operatorTrace (E U * radialPathOperator Ω v τ hτ (vs ++ us)) := by
    rw [(operatorTrace_cyclic_insertion (hE U) Y Z).2, radialPathOperator_append]
  refine ⟨fun U => (operatorTrace_cyclic_insertion (hE U) Y Z).1, ?_, ?_⟩
  · exact h.2.1.congr (Filter.Eventually.of_forall fun U => (hc U).symm)
  · change (∫ U, ‖operatorTrace (Y * E U * Z)‖ ∂frameAverage d) ≤ _
    simp_rw [hc]
    exact h.2.2

theorem uniform_radialPositionAngular_cyclicPaths {T : ℝ} (_hT : 0 ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ,
          ∀ us vs : List RadialPathFactor, ∀ z w : CompactRadialProfile,
            v + z.radius ≤ t → v + w.radius ≤ t →
              (∀ u ∈ us, u.Enclosed v t) → (∀ u ∈ vs, u.Enclosed v t) →
                ∀ ε : ℝ≥0, ∀ r : Point d,
                  ∀ a : BoundedContinuousFunction (ℝ × ℝ) ℝ, ∀ L : ℝ≥0,
                    LipschitzWith L a → (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                      ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                        let Y := radialPathOperator Ω v τ hτ us
                        let Z := radialPathOperator Ω v τ hτ vs
                        let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
                          multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω) *
                            (w.symbol v).operator volume
                        (∀ U, IsTraceClass (Y * E U * Z)) ∧
                          Integrable (fun U => operatorTrace (Y * E U * Z)) (frameAverage d) ∧
                          (∫ U, ‖operatorTrace (Y * E U * Z)‖ ∂frameAverage d) ≤
                            radialAngularComplementaryPathConstant ε L T τ z w (vs ++ us) *
                              relativeHeatMass Ω hfinite / Real.sqrt d := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v us vs z w hz hw hus hvs ε r a L ha hr τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  exact radialPositionAngular_cyclicPath_trace_le Ω hfinite hpos hd4 ε r a ha hr
    us vs z w hz hw hus hvs ht htT hp hτ

end HighDimensionalNeumannPolya
