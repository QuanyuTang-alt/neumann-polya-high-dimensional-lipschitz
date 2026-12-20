module

public import HighDimensionalNeumannPolya.FrameCompactPositionComplementTrace
public import HighDimensionalNeumannPolya.FrameCompactEdgeDampedTrace

/-!
All actual compact angular complementary words. A word containing a
damped edge is split at that literal edge; a nonempty word without one
uses the position path reduction. The empty complement has zero trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def compactDampedPrefix (before : List FrameCompactEdge) (q : FrameCompactEdge) :
    List FrameRadialPathFactor :=
  frameCompactWordPath before ++ [.angular q.left.angular]

def compactDampedSuffix (q : FrameCompactEdge) (after : List FrameCompactEdge) :
    List FrameRadialPathFactor :=
  [.angular q.right.angular] ++ frameCompactWordPath after

variable {d : ℕ}

theorem frameCompactWord_damped_split (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (before after : List FrameCompactEdge) (q : FrameCompactEdge)
    (hq : q.kind = .damped) (U : OrthogonalFrame d) :
    frameCompactWordOperator Ω v τ hτ ε r (before ++ q :: after) U =
      frameRadialPathOperator Ω v τ hτ ε r (compactDampedPrefix before q) U *
        radialDampedOperator Ω v q.left.radial q.right.radial τ hτ *
          frameRadialPathOperator Ω v τ hτ ε r (compactDampedSuffix q after) U := by
  rw [frameCompactWordOperator_append]
  change frameCompactWordOperator Ω v τ hτ ε r before U *
    (q.operator Ω v τ hτ ε r U * frameCompactWordOperator Ω v τ hτ ε r after U) = _
  rw [q.operator_factor, frameCompactWordOperator_eq_path, frameCompactWordOperator_eq_path]
  unfold compactDampedPrefix compactDampedSuffix
  rw [frameRadialPathOperator_append, frameRadialPathOperator_append]
  have hrad : q.radial.operator Ω v τ hτ =
      radialDampedOperator Ω v q.left.radial q.right.radial τ hτ := by
    change (q.left.radial.symbol v).operator volume * q.kind.operator Ω τ hτ *
      (q.right.radial.symbol v).operator volume = _
    rw [hq]
    rfl
  rw [hrad]
  simp only [frameRadialPathOperator, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, FrameRadialPathFactor.operator, mul_assoc]

theorem frameCompactEdge_dampedComplement_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (s q : FrameCompactEdge) (before after : List FrameCompactEdge)
    (hq : q.kind = .damped) {v t T : ℝ} (hs : s.Enclosed v t) (hqe : q.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let E := s.angularOperator Ω v τ hτ ε r a
    let J := frameCompactWordOperator Ω v τ hτ ε r (before ++ q :: after)
    (∀ U, IsTraceClass (E U * J U)) ∧
      Integrable (fun U => operatorTrace (E U * J U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (E U * J U)‖ ∂frameAverage d) ≤
        frameCompactEdgeDampedConstant ε L T τ s q.left.radial q.right.radial
          (compactDampedPrefix before q) (compactDampedSuffix q after) *
            relativeHeatMass Ω hfinite / Real.sqrt d := by
  simp_rw [frameCompactWord_damped_split Ω v hτ ε r before after q hq]
  exact frameCompactEdge_dampedPath_trace_le Ω hfinite hpos hd ε r a ha hr s
    q.left.radial q.right.radial (compactDampedPrefix before q) (compactDampedSuffix q after)
      hs hqe.1 hqe.2 ht htT hp hτ

theorem frameCompactEdge_emptyComplement_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : FrameCompactEdge)
    {v t : ℝ} (hs : s.Enclosed v t) {τ : ℝ≥0} (hτ : 0 < τ)
    (ε : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (U : OrthogonalFrame d) :
    operatorTrace (s.angularOperator Ω v τ hτ ε r a U) = 0 := by
  rw [← s.symbol_commutator]
  exact (multiplierCommutator_trace_zero _
    (s.isTraceClass Ω hfinite hs hτ ε r U)).2

theorem frameCompactEdge_complement_trace_constant
    (ε L : ℝ≥0) (T : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (s : FrameCompactEdge) (as : List FrameCompactEdge) :
    ∃ C : ℝ, ∀ d : ℕ, ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → 4 ≤ d →
      ∀ r : Point d, ∀ a : BoundedContinuousFunction (ℝ × ℝ) ℝ,
      LipschitzWith L a → (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      ∀ v t : ℝ, s.Enclosed v t → (∀ b ∈ as, b.Enclosed v t) →
      0 ≤ t → t ≤ T → 2 * |t| ≤ (d : ℝ) / 2 →
      let E := s.angularOperator Ω v τ hτ ε r a
      let J := frameCompactWordOperator Ω v τ hτ ε r as
      (∀ U, IsTraceClass (E U * J U)) ∧
        Integrable (fun U => operatorTrace (E U * J U)) (frameAverage d) ∧
        (∫ U, ‖operatorTrace (E U * J U)‖ ∂frameAverage d) ≤
          C * relativeHeatMass Ω hfinite / Real.sqrt d := by
  classical
  by_cases hne : as = []
  · subst as
    refine ⟨0, ?_⟩
    intro d Ω hfinite _ _ r a _ _ v t hs _ _ _ _
    change (∀ U, IsTraceClass (s.angularOperator Ω v τ hτ ε r a U * 1)) ∧
      Integrable (fun U => operatorTrace (s.angularOperator Ω v τ hτ ε r a U * 1)) _ ∧ _
    simp only [mul_one]
    have he (U : OrthogonalFrame d) := frameCompactEdge_emptyComplement_trace_zero Ω hfinite
      s hs hτ ε r a U
    refine ⟨fun U => s.angularOperator_isTraceClass Ω hfinite hs hτ ε r a U, ?_, ?_⟩
    · simp_rw [he]
      exact integrable_zero _ _ _
    · change (∫ U, ‖operatorTrace (s.angularOperator Ω v τ hτ ε r a U)‖ ∂frameAverage d) ≤
        0 * relativeHeatMass Ω hfinite / Real.sqrt d
      simp_rw [he]
      simp only [norm_zero, integral_zero, zero_mul, zero_div, le_refl]
  · by_cases hm : ∃ q ∈ as, q.kind = .damped
    · obtain ⟨q, hqm, hq⟩ := hm
      obtain ⟨before, after, hsplit⟩ := List.mem_iff_append.mp hqm
      subst as
      refine ⟨frameCompactEdgeDampedConstant ε L T τ s q.left.radial q.right.radial
        (compactDampedPrefix before q) (compactDampedSuffix q after), ?_⟩
      intro d Ω hfinite hpos hd r a ha hr v t hs has ht htT hp
      exact frameCompactEdge_dampedComplement_trace_le Ω hfinite hpos hd ε r a ha hr s q
        before after hq hs (has q (by simp only [List.mem_append, List.mem_cons, true_or, or_true]))
          ht htT hp hτ
    · have hk : ∀ q ∈ as, q.kind = .position := by
        intro q hqm
        cases hq : q.kind with
        | position => rfl
        | damped => exact False.elim (hm ⟨q, hqm, hq⟩)
      refine ⟨frameCompactEdgeProjectionConstant ε L T (frameCompactWordWeights as) s, ?_⟩
      intro d Ω hfinite hpos hd r a ha hr v t hs has ht htT hp
      exact frameCompactEdge_positionComplement_trace_le Ω hfinite hpos hd hτ ε r a ha hr
        as hne hk s hs has ht htT hp

end HighDimensionalNeumannPolya
