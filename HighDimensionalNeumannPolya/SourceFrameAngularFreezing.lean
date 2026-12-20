module

public import HighDimensionalNeumannPolya.FrameCompactAngularTraceMovement

/-!
Finite same-frame freezing of all angular factors in a supported source
word. The common radial cutoff is kept fixed throughout the movement.
Every constant is selected before dimension, domain, frame and shift.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def SourceFrameCompactLetter.eraseAngular (a : SourceFrameCompactLetter) :
    SourceFrameCompactLetter :=
  ⟨SmoothAngularRadialWeight.ofRadial a.weight.radial, a.kind⟩

def SourceFrameCompactLetter.absorbAngular
    (a b : SourceFrameCompactLetter) : SourceFrameCompactLetter where
  weight := {
    radial := a.weight.radial
    angular := a.weight.angular * b.weight.angular
    smooth := a.weight.smooth.mul b.weight.smooth
    lipschitzConstant := ⟨‖a.weight.angular‖ * b.weight.lipschitzConstant +
      ‖b.weight.angular‖ * a.weight.lipschitzConstant, by positivity⟩
    lipschitz := boundedAngular_lipschitz_mul _ _ a.weight.lipschitz b.weight.lipschitz }
  kind := a.kind

def sourceFrameCommonEdges (C : CompactRadialProfile)
    (as : List SourceFrameCompactLetter) : List FrameCompactEdge :=
  as.map (SourceFrameCompactLetter.supported C)

def sourceFrameFrozenFirst :
    List SourceFrameCompactLetter → SourceFrameCompactLetter → SourceFrameCompactLetter
  | [], a => a
  | b :: bs, a => sourceFrameFrozenFirst bs (a.absorbAngular b)

def sourceFrameFrozenWord (a : SourceFrameCompactLetter)
    (before as : List SourceFrameCompactLetter) : List SourceFrameCompactLetter :=
  sourceFrameFrozenFirst as a :: (before ++ as.map SourceFrameCompactLetter.eraseAngular)

def sourceFrameAngularFreezingConstant (ε : ℝ≥0) (T : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (C : CompactRadialProfile) :
    List SourceFrameCompactLetter → SourceFrameCompactLetter →
      List SourceFrameCompactLetter → ℝ
  | [], _, _ => 0
  | b :: bs, a, before =>
    finiteFrameCompactAngularMovementConstant ε b.weight.lipschitzConstant T τ hτ []
      (sourceFrameCommonEdges C (a :: before))
      (sourceFrameCommonEdges C (b.eraseAngular :: bs)) +
        sourceFrameAngularFreezingConstant ε T τ hτ C bs
          (a.absorbAngular b) (before ++ [b.eraseAngular])

variable {d : ℕ}

theorem sourceFrameCommonEdges_append (C : CompactRadialProfile)
    (as bs : List SourceFrameCompactLetter) :
    sourceFrameCommonEdges C (as ++ bs) =
      sourceFrameCommonEdges C as ++ sourceFrameCommonEdges C bs :=
  List.map_append

theorem sourceFrameCommonEdges_enclosed (C : CompactRadialProfile)
    (as : List SourceFrameCompactLetter) {v t : ℝ}
    (hs : ∀ a ∈ as, v + a.weight.radial.radius ≤ t) (hC : v + C.radius ≤ t) :
    ∀ s ∈ sourceFrameCommonEdges C as, s.Enclosed v t := by
  intro s hsm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hsm
  exact ⟨hs a ha, hC⟩

theorem SourceFrameCompactLetter.supported_angular_factor
    (Ω : Opens (Point d)) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (ε : ℝ≥0) (r : Point d) (C : CompactRadialProfile)
    (a : SourceFrameCompactLetter) (U : OrthogonalFrame d) :
    (a.supported C).operator Ω v τ hτ ε r U =
      (frameAngularSymbol ε r a.weight.angular U).operator volume *
        (a.eraseAngular.supported C).operator Ω v τ hτ ε r U := by
  change (a.weight.symbol ε r v U).operator volume * a.kind.operator Ω τ hτ *
    ((SmoothAngularRadialWeight.ofRadial C).symbol ε r v U).operator volume =
    (frameAngularSymbol ε r a.weight.angular U).operator volume *
      (((SmoothAngularRadialWeight.ofRadial a.weight.radial).symbol ε r v U).operator volume *
        a.kind.operator Ω τ hτ *
          ((SmoothAngularRadialWeight.ofRadial C).symbol ε r v U).operator volume)
  simp only [SmoothAngularRadialWeight.ofRadial_operator]
  unfold SmoothAngularRadialWeight.symbol
  rw [boundedSymbolMul_operator, boundedSymbol_operator_mul_comm volume]
  simp only [mul_assoc]

theorem SourceFrameCompactLetter.supported_absorbAngular
    (Ω : Opens (Point d)) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (ε : ℝ≥0) (r : Point d) (C : CompactRadialProfile)
    (a b : SourceFrameCompactLetter) (U : OrthogonalFrame d) :
    ((a.absorbAngular b).supported C).operator Ω v τ hτ ε r U =
      (frameAngularSymbol ε r b.weight.angular U).operator volume *
        (a.supported C).operator Ω v τ hτ ε r U := by
  have hmul : (frameAngularSymbol ε r (a.weight.angular * b.weight.angular) U).operator volume =
      (frameAngularSymbol ε r b.weight.angular U).operator volume *
        (frameAngularSymbol ε r a.weight.angular U).operator volume := by
    rw [← boundedSymbolMul_operator]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    change ((a.weight.angular _) * (b.weight.angular _) : ℝ) =
      (b.weight.angular _ : ℂ) * (a.weight.angular _ : ℂ)
    rw [Complex.ofReal_mul, mul_comm]
  change (boundedSymbolMul (a.weight.radial.symbol v)
    (frameAngularSymbol ε r (a.weight.angular * b.weight.angular) U)).operator volume *
      a.kind.operator Ω τ hτ *
        ((SmoothAngularRadialWeight.ofRadial C).symbol ε r v U).operator volume =
    (frameAngularSymbol ε r b.weight.angular U).operator volume *
      ((a.weight.symbol ε r v U).operator volume * a.kind.operator Ω τ hτ *
        ((SmoothAngularRadialWeight.ofRadial C).symbol ε r v U).operator volume)
  simp only [boundedSymbolMul_operator, SmoothAngularRadialWeight.ofRadial_operator]
  rw [hmul, ← mul_assoc, boundedSymbol_operator_mul_comm volume (a.weight.radial.symbol v)]
  simp only [SmoothAngularRadialWeight.symbol, boundedSymbolMul_operator, mul_assoc]

theorem sourceFrameCommonWord_angular_step (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d) (C : CompactRadialProfile)
    (a b : SourceFrameCompactLetter) (before bs : List SourceFrameCompactLetter)
    (U : OrthogonalFrame d) :
    let P := frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCommonEdges C (a :: before)) U
    let Q := frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCommonEdges C (b.eraseAngular :: bs)) U
    let M := (frameAngularSymbol ε r b.weight.angular U).operator volume
    frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCommonEdges C (a :: (before ++ b :: bs))) U = P * M * Q ∧
    frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCommonEdges C
        (a.absorbAngular b :: ((before ++ [b.eraseAngular]) ++ bs))) U = M * P * Q := by
  have he : a :: (before ++ b :: bs) = (a :: before) ++ (b :: bs) := rfl
  rw [he, sourceFrameCommonEdges_append, frameCompactWordOperator_append]
  have hf : a.absorbAngular b :: ((before ++ [b.eraseAngular]) ++ bs) =
      (a.absorbAngular b :: before) ++ (b.eraseAngular :: bs) := by
    simp only [List.cons_append, List.append_assoc, List.nil_append]
  rw [hf, sourceFrameCommonEdges_append, frameCompactWordOperator_append]
  constructor
  · change _ * ((b.supported C).operator Ω v τ hτ ε r U *
      frameCompactWordOperator Ω v τ hτ ε r (sourceFrameCommonEdges C bs) U) = _
    rw [b.supported_angular_factor Ω v hτ ε r C U]
    simp only [sourceFrameCommonEdges, List.map_cons, frameCompactWordOperator,
      List.prod_cons, mul_assoc]
  · change (((a.absorbAngular b).supported C).operator Ω v τ hτ ε r U *
      frameCompactWordOperator Ω v τ hτ ε r (sourceFrameCommonEdges C before) U) * _ = _
    rw [a.supported_absorbAngular Ω v hτ ε r C b U]
    simp only [sourceFrameCommonEdges, List.map_cons, frameCompactWordOperator,
      List.prod_cons, mul_assoc]

theorem sourceFrameCommonWord_angular_step_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (C : CompactRadialProfile) (a b : SourceFrameCompactLetter)
    (before bs : List SourceFrameCompactLetter) {v t T : ℝ}
    (hs : ∀ x ∈ a :: (before ++ b :: bs), v + x.weight.radial.radius ≤ t)
    (hC : v + C.radius ≤ t) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * |t| ≤ (d : ℝ) / 2) {τ : ℝ≥0} (hτ : 0 < τ) :
    let X := fun U : OrthogonalFrame d => frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCommonEdges C (a :: (before ++ b :: bs))) U
    let Y := fun U : OrthogonalFrame d => frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCommonEdges C
        (a.absorbAngular b :: ((before ++ [b.eraseAngular]) ++ bs))) U
    let K := finiteFrameCompactAngularMovementConstant ε b.weight.lipschitzConstant T τ hτ []
      (sourceFrameCommonEdges C (a :: before))
      (sourceFrameCommonEdges C (b.eraseAngular :: bs))
    Integrable (fun U => operatorTrace (X U) - operatorTrace (Y U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (X U) - operatorTrace (Y U)‖ ∂frameAverage d) ≤
        K * relativeHeatMass Ω hfinite / Real.sqrt d := by
  let P := sourceFrameCommonEdges C (a :: before)
  let Q := sourceFrameCommonEdges C (b.eraseAngular :: bs)
  have hP : P ≠ [] := List.cons_ne_nil _ _
  have hPQ : ∀ s ∈ [] ++ P ++ Q, s.Enclosed v t := by
    intro s hsm
    simp only [List.nil_append, List.mem_append] at hsm
    rcases hsm with hsm | hsm
    · apply sourceFrameCommonEdges_enclosed C (a :: before) _ hC s hsm
      intro x hx
      apply hs x
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (List.mem_append_left _ hx)
    · apply sourceFrameCommonEdges_enclosed C (b.eraseAngular :: bs) _ hC s hsm
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs b (List.mem_cons_of_mem a
          (List.mem_append_right _ List.mem_cons_self))
      · exact hs x (List.mem_cons_of_mem a
          (List.mem_append_right _ (List.mem_cons_of_mem b hx)))
  have h := frameCompactAngularMovement_difference_trace_le Ω hfinite hpos hd ε r
    b.weight.angular b.weight.lipschitz hr [] P Q hP hPQ ht htT hp hτ
  have he (U : OrthogonalFrame d) := sourceFrameCommonWord_angular_step Ω v hτ ε r C
    a b before bs U
  have hh := h.2.1
  change Integrable (fun U : OrthogonalFrame d => operatorTrace
      (1 * (frameAngularSymbol ε r b.weight.angular U).operator volume *
        frameCompactWordOperator Ω v τ hτ ε r P U *
          frameCompactWordOperator Ω v τ hτ ε r Q U) -
      operatorTrace (1 * frameCompactWordOperator Ω v τ hτ ε r P U *
        (frameAngularSymbol ε r b.weight.angular U).operator volume *
          frameCompactWordOperator Ω v τ hτ ε r Q U)) (frameAverage d) at hh
  simp only [one_mul] at hh
  have hn := h.2.2
  change (∫ U : OrthogonalFrame d, ‖operatorTrace
      (1 * (frameAngularSymbol ε r b.weight.angular U).operator volume *
        frameCompactWordOperator Ω v τ hτ ε r P U *
          frameCompactWordOperator Ω v τ hτ ε r Q U) -
      operatorTrace (1 * frameCompactWordOperator Ω v τ hτ ε r P U *
        (frameAngularSymbol ε r b.weight.angular U).operator volume *
          frameCompactWordOperator Ω v τ hτ ε r Q U)‖ ∂frameAverage d) ≤
    finiteFrameCompactAngularMovementConstant ε b.weight.lipschitzConstant T τ hτ [] P Q *
      relativeHeatMass Ω hfinite / Real.sqrt d at hn
  simp only [one_mul] at hn
  have hi : Integrable (fun U => operatorTrace
      (frameCompactWordOperator Ω v τ hτ ε r
        (sourceFrameCommonEdges C (a :: (before ++ b :: bs))) U) -
      operatorTrace (frameCompactWordOperator Ω v τ hτ ε r
        (sourceFrameCommonEdges C
          (a.absorbAngular b :: ((before ++ [b.eraseAngular]) ++ bs))) U)) (frameAverage d) := by
    apply hh.neg.congr
    exact Filter.Eventually.of_forall fun U => by
      change -(operatorTrace _ - operatorTrace _) = _
      dsimp only
      rw [(he U).1, (he U).2, neg_sub]
  refine ⟨hi, ?_⟩
  convert hn using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => by
    dsimp only
    rw [(he U).1, (he U).2, norm_sub_rev]

theorem sourceFrameFrozenFirst_radial (as : List SourceFrameCompactLetter)
    (a : SourceFrameCompactLetter) :
    (sourceFrameFrozenFirst as a).weight.radial = a.weight.radial := by
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih (a.absorbAngular b)

theorem sourceFrameFrozenWord_step (a b : SourceFrameCompactLetter)
    (before bs : List SourceFrameCompactLetter) :
    sourceFrameFrozenWord (a.absorbAngular b) (before ++ [b.eraseAngular]) bs =
      sourceFrameFrozenWord a before (b :: bs) := by
  simp only [sourceFrameFrozenWord, sourceFrameFrozenFirst, List.map_cons,
    List.append_assoc, List.singleton_append]

theorem sourceFrameAngularFreezing_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (C : CompactRadialProfile) (a : SourceFrameCompactLetter)
    (before as : List SourceFrameCompactLetter) {v t T : ℝ}
    (hs : ∀ x ∈ a :: (before ++ as), v + x.weight.radial.radius ≤ t)
    (hC : v + C.radius ≤ t) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * |t| ≤ (d : ℝ) / 2) {τ : ℝ≥0} (hτ : 0 < τ) :
    let X := fun U : OrthogonalFrame d => frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCommonEdges C (a :: (before ++ as))) U
    let Y := fun U : OrthogonalFrame d => frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCommonEdges C (sourceFrameFrozenWord a before as)) U
    Integrable (fun U => operatorTrace (X U) - operatorTrace (Y U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (X U) - operatorTrace (Y U)‖ ∂frameAverage d) ≤
        sourceFrameAngularFreezingConstant ε T τ hτ C as a before *
          relativeHeatMass Ω hfinite / Real.sqrt d := by
  induction as generalizing a before with
  | nil =>
    simp only [sourceFrameFrozenWord, sourceFrameFrozenFirst, List.map_nil,
      List.append_nil, sub_self, norm_zero, integral_zero, sourceFrameAngularFreezingConstant,
      zero_mul, zero_div]
    exact ⟨integrable_zero _ _ _, le_rfl⟩
  | cons b bs ih =>
    have hstep := sourceFrameCommonWord_angular_step_trace_le Ω hfinite hpos hd ε r hr
      C a b before bs hs hC ht htT hp hτ
    have hs' : ∀ x ∈ a.absorbAngular b :: ((before ++ [b.eraseAngular]) ++ bs),
        v + x.weight.radial.radius ≤ t := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs a List.mem_cons_self
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | rfl) | hx
        · exact hs x (List.mem_cons_of_mem a (List.mem_append_left _ hx))
        · exact hs b (List.mem_cons_of_mem a (List.mem_append_right _ List.mem_cons_self))
        · exact hs x (List.mem_cons_of_mem a
            (List.mem_append_right _ (List.mem_cons_of_mem b hx)))
    have hrest := ih (a.absorbAngular b) (before ++ [b.eraseAngular]) hs'
    rw [sourceFrameFrozenWord_step] at hrest
    let X := fun U : OrthogonalFrame d => operatorTrace
      (frameCompactWordOperator Ω v τ hτ ε r
        (sourceFrameCommonEdges C (a :: (before ++ b :: bs))) U)
    let Z := fun U : OrthogonalFrame d => operatorTrace
      (frameCompactWordOperator Ω v τ hτ ε r (sourceFrameCommonEdges C
        (a.absorbAngular b :: ((before ++ [b.eraseAngular]) ++ bs))) U)
    let Y := fun U : OrthogonalFrame d => operatorTrace
      (frameCompactWordOperator Ω v τ hτ ε r
        (sourceFrameCommonEdges C (sourceFrameFrozenWord a before (b :: bs))) U)
    have he (U : OrthogonalFrame d) : X U - Y U = (X U - Z U) + (Z U - Y U) := by ring
    have hi : Integrable (fun U => X U - Y U) (frameAverage d) := by
      simp_rw [he]
      exact hstep.1.add hrest.1
    refine ⟨hi, ?_⟩
    have hn := integral_mono hi.norm (hstep.1.norm.add hrest.1.norm)
      (fun U => by rw [he]; exact norm_add_le _ _)
    simp only [Pi.add_apply] at hn
    rw [integral_add hstep.1.norm hrest.1.norm] at hn
    exact (hn.trans (add_le_add hstep.2 hrest.2)).trans_eq (by
      rw [sourceFrameAngularFreezingConstant]
      ring)

end HighDimensionalNeumannPolya
