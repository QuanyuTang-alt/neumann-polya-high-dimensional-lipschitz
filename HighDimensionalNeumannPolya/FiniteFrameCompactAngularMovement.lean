module

public import HighDimensionalNeumannPolya.FrameCompactComplementTrace
public import HighDimensionalNeumannPolya.FiniteAngularTraceSums

/-!
Moving an actual angular multiplier across any finite subword whose
kernel endpoints contain smooth compact radial and angular factors.
All factors use the same orthogonal frame. Exact finite telescoping
and the complementary-word estimates give the averaged trace rate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def firstFrameCompactAngularOperator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (s : FirstWordDescriptor FrameCompactEdge) (U : OrthogonalFrame d) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  s.eval (fun b => b.operator Ω v τ hτ ε r U)
    ((frameAngularSymbol ε r a U).operator volume)

theorem firstFrameCompactAngularOperator_trace_cyclic (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (s : FirstWordDescriptor FrameCompactEdge) {v t : ℝ} (hs : s.edge.Enclosed v t)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (U : OrthogonalFrame d) :
    IsTraceClass (firstFrameCompactAngularOperator Ω v τ hτ ε r a s U) ∧
      operatorTrace (firstFrameCompactAngularOperator Ω v τ hτ ε r a s U) =
        operatorTrace (s.edge.angularOperator Ω v τ hτ ε r a U *
          frameCompactWordOperator Ω v τ hτ ε r (s.after ++ s.before) U) := by
  unfold firstFrameCompactAngularOperator FirstWordDescriptor.eval
  rw [s.edge.symbol_commutator]
  change IsTraceClass (frameCompactWordOperator Ω v τ hτ ε r s.before U *
    s.edge.angularOperator Ω v τ hτ ε r a U *
      frameCompactWordOperator Ω v τ hτ ε r s.after U) ∧ _
  rw [frameCompactWordOperator_append]
  exact operatorTrace_cyclic_insertion
    (s.edge.angularOperator_isTraceClass Ω hfinite hs hτ ε r a U) _ _

theorem firstFrameCompactAngularOperator_trace_constant
    (ε L : ℝ≥0) (T : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (s : FirstWordDescriptor FrameCompactEdge) :
    ∃ C : ℝ, ∀ d : ℕ, ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → 4 ≤ d →
      ∀ r : Point d, ∀ a : BoundedContinuousFunction (ℝ × ℝ) ℝ,
      LipschitzWith L a → (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      ∀ v t : ℝ, (∀ b ∈ s.word, b.Enclosed v t) →
      0 ≤ t → t ≤ T → 2 * |t| ≤ (d : ℝ) / 2 →
      (∀ U, IsTraceClass (firstFrameCompactAngularOperator Ω v τ hτ ε r a s U)) ∧
        Integrable (fun U => operatorTrace
          (firstFrameCompactAngularOperator Ω v τ hτ ε r a s U)) (frameAverage d) ∧
        (∫ U, ‖operatorTrace (firstFrameCompactAngularOperator Ω v τ hτ ε r a s U)‖
          ∂frameAverage d) ≤ C * relativeHeatMass Ω hfinite / Real.sqrt d := by
  obtain ⟨C, hC⟩ := frameCompactEdge_complement_trace_constant ε L T hτ
    s.edge (s.after ++ s.before)
  refine ⟨C, ?_⟩
  intro d Ω hfinite hpos hd r a ha hr v t hs ht htT hp
  have he : s.edge.Enclosed v t := hs s.edge
    (by simp only [FirstWordDescriptor.word, List.mem_append, List.mem_cons, true_or, or_true])
  have hcompl : ∀ b ∈ s.after ++ s.before, b.Enclosed v t := by
    intro b hb
    have hmem : b ∈ s.word := by
      simp only [List.mem_append] at hb
      rcases hb with hb | hb
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
      · exact List.mem_append_left _ hb
    exact hs b hmem
  have h := hC d Ω hfinite hpos hd r a ha hr v t he hcompl ht htT hp
  have hcyc (U : OrthogonalFrame d) :=
    firstFrameCompactAngularOperator_trace_cyclic Ω hfinite s he hτ ε r a U
  refine ⟨fun U => (hcyc U).1, ?_, ?_⟩
  · exact h.2.1.congr (Filter.Eventually.of_forall fun U => (hcyc U).2.symm)
  · simp_rw [(hcyc _).2]
    exact h.2.2

/- The constants are chosen from the three proved complementary cases,
before dimension, domain, frame, shift, and angular function are given. -/
def firstFrameCompactAngularConstant (ε L : ℝ≥0) (T : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (s : FirstWordDescriptor FrameCompactEdge) : ℝ :=
  (firstFrameCompactAngularOperator_trace_constant ε L T hτ s).choose

theorem firstFrameCompactAngularOperator_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (s : FirstWordDescriptor FrameCompactEdge) {v t T : ℝ}
    (hs : ∀ b ∈ s.word, b.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    (∀ U, IsTraceClass (firstFrameCompactAngularOperator Ω v τ hτ ε r a s U)) ∧
      Integrable (fun U => operatorTrace (firstFrameCompactAngularOperator Ω v τ hτ ε r a s U))
        (frameAverage d) ∧
      (∫ U, ‖operatorTrace (firstFrameCompactAngularOperator Ω v τ hτ ε r a s U)‖
        ∂frameAverage d) ≤ firstFrameCompactAngularConstant ε L T τ hτ s *
          relativeHeatMass Ω hfinite / Real.sqrt d :=
  (firstFrameCompactAngularOperator_trace_constant ε L T hτ s).choose_spec
    d Ω hfinite hpos hd r a ha hr v t hs ht htT hp

def surroundedFirstFrameCompactDescriptors (before as after : List FrameCompactEdge) :
    List (FirstWordDescriptor FrameCompactEdge) :=
  (firstWordDescriptors as).map (FirstWordDescriptor.surround before after)

def finiteFrameCompactAngularMovementConstant (ε L : ℝ≥0) (T : ℝ) (τ : ℝ≥0)
    (hτ : 0 < τ) (before as after : List FrameCompactEdge) : ℝ :=
  ((surroundedFirstFrameCompactDescriptors before as after).map
    (firstFrameCompactAngularConstant ε L T τ hτ)).sum

theorem firstFrameCompactAngularOperator_surround (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (U : OrthogonalFrame d)
    (before after : List FrameCompactEdge) (s : FirstWordDescriptor FrameCompactEdge) :
    firstFrameCompactAngularOperator Ω v τ hτ ε r a (s.surround before after) U =
      frameCompactWordOperator Ω v τ hτ ε r before U *
        firstFrameCompactAngularOperator Ω v τ hτ ε r a s U *
          frameCompactWordOperator Ω v τ hτ ε r after U := by
  unfold firstFrameCompactAngularOperator
  exact FirstWordDescriptor.eval_surround _ _ _ _ _

theorem angularCommutator_frameCompactSubword (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (U : OrthogonalFrame d)
    (before as after : List FrameCompactEdge) :
    frameCompactWordOperator Ω v τ hτ ε r before U *
      multiplierCommutator (frameAngularSymbol ε r a U)
        (frameCompactWordOperator Ω v τ hτ ε r as U) *
          frameCompactWordOperator Ω v τ hτ ε r after U =
      ((surroundedFirstFrameCompactDescriptors before as after).map
        (fun s => firstFrameCompactAngularOperator Ω v τ hτ ε r a s U)).sum := by
  have he : multiplierCommutator (frameAngularSymbol ε r a U)
      (frameCompactWordOperator Ω v τ hτ ε r as U) =
        ((firstWordDescriptors as).map
          (fun s => firstFrameCompactAngularOperator Ω v τ hτ ε r a s U)).sum :=
    (firstWordDescriptors_sum (fun s : FrameCompactEdge => s.operator Ω v τ hτ ε r U)
      ((frameAngularSymbol ε r a U).operator volume) as).symm
  rw [he]
  calc
    _ = ((firstWordDescriptors as).map (fun s =>
        frameCompactWordOperator Ω v τ hτ ε r before U *
          firstFrameCompactAngularOperator Ω v τ hτ ε r a s U *
            frameCompactWordOperator Ω v τ hτ ε r after U)).sum := by
      simpa only [List.map_map, Function.comp_def] using
        (finiteWord_sum_sandwich (frameCompactWordOperator Ω v τ hτ ε r before U)
          (frameCompactWordOperator Ω v τ hτ ε r after U)
          ((firstWordDescriptors as).map
            (fun s => firstFrameCompactAngularOperator Ω v τ hτ ε r a s U))).symm
    _ = _ := by
      simp only [surroundedFirstFrameCompactDescriptors, List.map_map, Function.comp_def,
        firstFrameCompactAngularOperator_surround]

theorem finiteFrameCompactAngularMovement_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (before as after : List FrameCompactEdge) {v t T : ℝ}
    (hs : ∀ b ∈ before ++ as ++ after, b.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let C := finiteFrameCompactAngularMovementConstant ε L T τ hτ before as after
    let D := fun U : OrthogonalFrame d => frameCompactWordOperator Ω v τ hτ ε r before U *
      multiplierCommutator (frameAngularSymbol ε r a U)
        (frameCompactWordOperator Ω v τ hτ ε r as U) *
          frameCompactWordOperator Ω v τ hτ ε r after U
    (∀ U, IsTraceClass (D U)) ∧
      Integrable (fun U => operatorTrace (D U)) (frameAverage d) ∧
      ((surroundedFirstFrameCompactDescriptors before as after).map (fun s =>
        ∫ U, ‖operatorTrace (firstFrameCompactAngularOperator Ω v τ hτ ε r a s U)‖
          ∂frameAverage d)).sum ≤ C * relativeHeatMass Ω hfinite / Real.sqrt d ∧
      (∫ U, ‖operatorTrace (D U)‖ ∂frameAverage d) ≤
        C * relativeHeatMass Ω hfinite / Real.sqrt d := by
  have h := list_averaged_trace_bound (frameAverage d)
    (surroundedFirstFrameCompactDescriptors before as after)
    (firstFrameCompactAngularOperator Ω v τ hτ ε r a)
    (firstFrameCompactAngularConstant ε L T τ hτ)
    (relativeHeatMass Ω hfinite / Real.sqrt d) (by
      intro s hmem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
      have hh := firstFrameCompactAngularOperator_trace_le Ω hfinite hpos hd ε r a ha hr
        (q.surround before after) (by
          rw [FirstWordDescriptor.word_surround, firstWordDescriptors_spec as q hq]
          exact hs) ht htT hp hτ
      simpa only [mul_div_assoc] using hh)
  simp_rw [angularCommutator_frameCompactSubword]
  simpa only [mul_div_assoc, finiteFrameCompactAngularMovementConstant] using h

theorem uniform_finiteFrameCompactAngularMovement {T : ℝ} :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ,
          ∀ ε : ℝ≥0, ∀ r : Point d,
            ∀ a : BoundedContinuousFunction (ℝ × ℝ) ℝ, ∀ L : ℝ≥0,
              LipschitzWith L a → (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                ∀ before as after : List FrameCompactEdge,
                  (∀ b ∈ before ++ as ++ after, b.Enclosed v t) →
                    ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                      let C := finiteFrameCompactAngularMovementConstant ε L T τ hτ before as after
                      let D := fun U : OrthogonalFrame d =>
                        frameCompactWordOperator Ω v τ hτ ε r before U *
                          multiplierCommutator (frameAngularSymbol ε r a U)
                            (frameCompactWordOperator Ω v τ hτ ε r as U) *
                              frameCompactWordOperator Ω v τ hτ ε r after U
                      Integrable (fun U => operatorTrace (D U)) (frameAverage d) ∧
                        (∫ U, ‖operatorTrace (D U)‖ ∂frameAverage d) ≤
                          C * relativeHeatMass Ω hfinite / Real.sqrt d := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v ε r a L ha hr before as after hs τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  have h := finiteFrameCompactAngularMovement_trace_le Ω hfinite hpos hd4 ε r a ha hr
    before as after hs ht htT hp hτ
  exact ⟨h.2.1, h.2.2.2⟩

end HighDimensionalNeumannPolya
