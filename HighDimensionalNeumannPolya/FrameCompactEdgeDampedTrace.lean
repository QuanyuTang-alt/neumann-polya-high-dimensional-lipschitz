module

public import HighDimensionalNeumannPolya.FrameCompactEdgeProjectionTrace

/-!
Angular factors at both endpoints of an insertion remain in the same
frame when its complementary path contains a supported damped factor.
The full path may contain any finite number of other angular factors.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def frameCompactEdgeDampedConstant (ε L : ℝ≥0) (T : ℝ) (τ : ℝ≥0)
    (s : FrameCompactEdge) (x y : CompactRadialProfile)
    (as bs : List FrameRadialPathFactor) : ℝ :=
  frameRadialPathBudget τ (.angular s.right.angular :: as) *
    frameRadialPathBudget τ (bs ++ [.angular s.left.angular]) *
      Real.sqrt (radialDampedSquareConstant T x y) *
        Real.sqrt (s.radial.angularConstant ε L T)

variable {d : ℕ}

private theorem cyclic_edge_path {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (L Q R A D B : H →L[ℂ] H)
    (hQ : IsTraceClass Q) :
    operatorTrace (L * Q * R * (A * D * B)) =
      operatorTrace (Q * (R * A * D * (B * L))) := by
  rw [mul_assoc (L * Q) R, (operatorTrace_cyclic_insertion hQ L _).2]
  simp only [mul_assoc]

theorem frameCompactEdge_dampedPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (s : FrameCompactEdge) (x y : CompactRadialProfile)
    (as bs : List FrameRadialPathFactor) {v t T : ℝ}
    (hs : s.Enclosed v t) (hx : v + x.radius ≤ t) (hy : v + y.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let E := s.angularOperator Ω v τ hτ ε r a
    let J := fun U : OrthogonalFrame d =>
      frameRadialPathOperator Ω v τ hτ ε r as U * radialDampedOperator Ω v x y τ hτ *
        frameRadialPathOperator Ω v τ hτ ε r bs U
    (∀ U, IsTraceClass (E U * J U)) ∧
      Integrable (fun U => operatorTrace (E U * J U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (E U * J U)‖ ∂frameAverage d) ≤
        frameCompactEdgeDampedConstant ε L T τ s x y as bs *
          relativeHeatMass Ω hfinite / Real.sqrt d := by
  let E := s.angularOperator Ω v τ hτ ε r a
  let J := fun U : OrthogonalFrame d =>
    frameRadialPathOperator Ω v τ hτ ε r as U * radialDampedOperator Ω v x y τ hτ *
      frameRadialPathOperator Ω v τ hτ ε r bs U
  let E₀ := s.radial.angularOperator Ω v τ hτ ε r a
  let J₀ := fun U : OrthogonalFrame d =>
    frameRadialPathOperator Ω v τ hτ ε r (.angular s.right.angular :: as) U *
      radialDampedOperator Ω v x y τ hτ *
        frameRadialPathOperator Ω v τ hτ ε r (bs ++ [.angular s.left.angular]) U
  have he (U : OrthogonalFrame d) : operatorTrace (E U * J U) = operatorTrace (E₀ U * J₀ U) := by
    dsimp only [E, E₀, J, J₀]
    rw [s.angularOperator_factor, frameRadialPathOperator_append]
    have clause (w : BoundedContinuousFunction (ℝ × ℝ) ℝ) (xs : List FrameRadialPathFactor) :
        frameRadialPathOperator Ω v τ hτ ε r (.angular w :: xs) U =
          (frameAngularSymbol ε r w U).operator volume *
            frameRadialPathOperator Ω v τ hτ ε r xs U := by
      simp only [frameRadialPathOperator, List.map_cons, List.prod_cons, FrameRadialPathFactor.operator]
    rw [clause, clause, show frameRadialPathOperator Ω v τ hτ ε r [] U = 1 by
      simp only [frameRadialPathOperator, List.map_nil, List.prod_nil], mul_one]
    exact cyclic_edge_path _ _ _ _ _ _ (s.radial.angularOperator_isTraceClass Ω hfinite hs hτ ε r a U)
  have h := frameRadialAngular_dampedPath_trace_le Ω hfinite hpos hd ε r a ha hr s.radial x y
    (.angular s.right.angular :: as) (bs ++ [.angular s.left.angular]) hs hx hy ht htT hp hτ
  change (∀ U, IsTraceClass (E₀ U * J₀ U)) ∧
    Integrable (fun U => operatorTrace (E₀ U * J₀ U)) _ ∧ _ at h
  refine ⟨fun U => (s.angularOperator_isTraceClass Ω hfinite hs hτ ε r a U).comp_right (J U), ?_, ?_⟩
  · exact h.2.1.congr (Filter.Eventually.of_forall fun U => (he U).symm)
  · change (∫ U, ‖operatorTrace (E U * J U)‖ ∂frameAverage d) ≤ _
    simp_rw [he]
    exact h.2.2

end HighDimensionalNeumannPolya
