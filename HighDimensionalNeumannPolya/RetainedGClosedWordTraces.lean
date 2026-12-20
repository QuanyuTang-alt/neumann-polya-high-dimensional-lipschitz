module

public import HighDimensionalNeumannPolya.RetainedGSingleDampedPositionTails

/-!
Exact trace identifications for the closed one-mark words. In particular,
the pure position word retains its genuine free integral, and the
single-damped words retain their actual right endpoint.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem retainedGProjectionWord_source_eq (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (T G : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (us : List PositiveRetainedGPowers) :
    projectionWord (positionProjection Ω)
      (us.map (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G)) =
        positionProjection Ω * scalarSourceWordOperator Ω τ hτ
          (us.map (fun u => (u, .position)))
          (fun x => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G x.1.powers x.1.positiveCutoff)
          Prod.snd := by
  have h := scalarSourceProjectionWord_eq Ω τ hτ us
    (fun u => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G u.powers u.positiveCutoff)
    (fun _ => .position) (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G)
    (fun _ _ => rfl) (fun _ _ => rfl)
  simpa only [scalarSourceWordOperator, List.map_map, Function.comp_def] using h

theorem retainedGMarkedClosedWord_position_trace_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (T G H : ℝ) (z : RetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ)
    (us : List PositiveRetainedGPowers) (hne : us ≠ []) :
    operatorTrace (retainedGMarkedClosedWordOperator Ω ε ha hδ hδt hl hR r hr G H z
      .position τ hτ (us.map (fun u => (u, .position)))) =
        operatorTrace (positionProjection Ω *
          (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume *
            projectionWord (positionProjection Ω)
              (us.map (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G))) := by
  have hn : us.map (fun u => (u, RadialKernelKind.position)) ≠ [] := by
    intro hh
    apply hne
    apply List.length_eq_zero_iff.mp
    have hh' := congrArg List.length hh
    simpa only [List.length_map, List.length_nil] using hh'
  have htrace := (retainedGMarkedClosedWord_trace_eq Ω hfinite ε ha hδ hδt hl hR r hr
    G H z .position τ hτ _ hn).2
  have he : (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume *
      (RadialKernelKind.position).operator Ω τ hτ * scalarSourceWordOperator Ω τ hτ
        (us.map (fun u => (u, .position)))
        (fun x => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G x.1.powers x.1.positiveCutoff)
        Prod.snd =
      (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume *
        projectionWord (positionProjection Ω)
          (us.map (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G)) := by
    rw [retainedGProjectionWord_source_eq Ω ε ha hδ hδt hl hR r hr T G τ hτ]
    rfl
  rw [he] at htrace
  let A := (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume *
    projectionWord (positionProjection Ω)
      (us.map (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G))
  have htA : IsTraceClass A := by
    dsimp only [A]
    rw [← he]
    exact retainedGMarkedClosedWord_raw_isTraceClass Ω hfinite ε
      ha hδ hδt hl hR r hr G H z .position τ hτ _ hn
  have hright : A * positionProjection Ω = A := by
    dsimp only [A]
    rw [mul_assoc, projectionWord_right _ (positionProjection_idempotent Ω)]
  have hc := operatorTrace_cyclic htA (positionProjection Ω)
  change operatorTrace (positionProjection Ω * A) = operatorTrace (A * positionProjection Ω) at hc
  rw [hright] at hc
  exact htrace.trans (by simpa only [A, mul_assoc] using hc.symm)

theorem retainedGMarkedClosedWord_singleMarkedDamped_trace_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (T G H : ℝ) (z : RetainedGPowers) (v : PositiveRetainedGPowers)
    (us : List PositiveRetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    operatorTrace (retainedGMarkedClosedWordOperator Ω ε ha hδ hδt hl hR r hr G H z .damped τ hτ
      ((v, .position) :: us.map (fun u => (u, .position)))) =
        operatorTrace (retainedGMarkedDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr
          R G H z v.powers τ hτ * projectionWord (positionProjection Ω)
            (us.map (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G))) := by
  rw [(retainedGMarkedClosedWord_trace_eq Ω hfinite ε ha hδ hδt hl hR r hr G H z .damped τ hτ
    _ (List.cons_ne_nil _ _)).2, retainedGProjectionWord_source_eq Ω ε ha hδ hδt hl hR r hr T G τ hτ]
  have hv :
      (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G v.powers v.positiveCutoff).operator volume =
        (retainedGSupportedSymbol ε ha (hδ.trans_le hδt) hl r hr R G v.powers).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    rfl
  simp only [scalarSourceWordOperator, List.map_cons, List.prod_cons,
    RadialKernelKind.operator]
  rw [hv]
  rfl

theorem retainedGMarkedClosedWord_singleDampedPositionTails_trace_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (T G H : ℝ) (z : RetainedGPowers) (us vs : List PositiveRetainedGPowers)
    (v w : PositiveRetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    operatorTrace (retainedGMarkedClosedWordOperator Ω ε ha hδ hδt hl hR r hr G H z .position τ hτ
      (us.map (fun u => (u, .position)) ++
        (v, .damped) :: (w, .position) :: vs.map (fun u => (u, .position)))) =
        operatorTrace (((retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume *
          projectionWord (positionProjection Ω)
            (us.map (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G))) *
              retainedGDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr R G v.powers w.powers τ hτ *
                projectionWord (positionProjection Ω)
                  (vs.map (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G))) := by
  let xs := us.map (fun u => (u, RadialKernelKind.position)) ++
    (v, .damped) :: (w, .position) :: vs.map (fun u => (u, .position))
  have hn : xs ≠ [] := by
    intro hn
    have hh := congrArg List.length hn
    simp only [xs, List.length_append, List.length_map, List.length_cons, List.length_nil] at hh
    omega
  rw [(retainedGMarkedClosedWord_trace_eq Ω hfinite ε ha hδ hδt hl hR r hr
    G H z .position τ hτ xs hn).2, scalarSourceWordOperator_append]
  rw [retainedGProjectionWord_source_eq Ω ε ha hδ hδt hl hR r hr T G τ hτ vs]
  have hv :
      (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G v.powers v.positiveCutoff).operator volume =
        (retainedGSupportedSymbol ε ha (hδ.trans_le hδt) hl r hr R G v.powers).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    rfl
  have hw :
      (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G w.powers w.positiveCutoff).operator volume =
        (retainedGSupportedSymbol ε ha (hδ.trans_le hδt) hl r hr R G w.powers).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    rfl
  simp only [scalarSourceWordOperator, List.map_cons, List.prod_cons,
    RadialKernelKind.operator]
  rw [hv, hw, retainedGProjectionWord_source_eq Ω ε ha hδ hδt hl hR r hr T G τ hτ us]
  simp only [retainedGDampedOperator, supportedDampedOperator, retainedGSupportedSymbol,
    ← ContinuousLinearMap.mul_def, scalarSourceWordOperator, RadialKernelKind.operator, mul_assoc]

end HighDimensionalNeumannPolya
