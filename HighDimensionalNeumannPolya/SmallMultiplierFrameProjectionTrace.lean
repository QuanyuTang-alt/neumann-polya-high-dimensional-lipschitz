module

public import HighDimensionalNeumannPolya.SmallMultiplierProjectionWords
public import HighDimensionalNeumannPolya.SourceFrameFrozenTrace

/-!
The small-multiplier estimate applied to the literal compact source
weights. The free term is the actual volume integral and the original
common cutoff is preserved.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def smallFramePrefixTraceBudget (ε : ℝ≥0) (T b C : ℝ) :
    List SmoothAngularRadialWeight → ℝ
  | [] => 0
  | u :: us => C * u.commutatorBound ε T * frameCompactProductBudget us +
      smallFramePrefixTraceBudget ε T (b * u.bound)
        (b * u.commutatorBound ε T + C * u.bound) us

def smallFrameSourceProjectionConstant (ε : ℝ≥0) (T C : ℝ)
    (a : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter) : ℝ :=
  smallFramePrefixTraceBudget ε T a.weight.bound
    (a.weight.commutatorBound ε T + C * a.weight.bound) (as.map (fun x => x.weight))

variable {d : ℕ}

def sourceFrameMarkedRelativeTrace (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (m : BoundedSymbol (Point d)) (as : List SourceFrameCompactLetter)
    (U : OrthogonalFrame d) : ℂ :=
  operatorTrace (m.operator volume * sourceFrameCompactWordOperator Ω v τ hτ ε r as U) -
    sourceRadialFreeCoefficient Ω (sourceFrameRadialLetters as) *
      ∫ ξ, m.symbol ξ * scalarFrameWord ε r v as U ξ

theorem smallFramePrefixTraceBudget_eq (ε : ℝ≥0) (r : Point d) (v T b C : ℝ)
    (us : List SmoothAngularRadialWeight) (U : OrthogonalFrame d) :
    smallPrefixTraceBudget b C (frameCompactLetters ε r v T us U) =
      smallFramePrefixTraceBudget ε T b C us := by
  induction us generalizing b C with
  | nil => rfl
  | cons u us ih =>
    change C * u.commutatorBound ε T *
        projectionProductBudget (frameCompactLetters ε r v T us U) +
        smallPrefixTraceBudget (b * u.bound)
          (b * u.commutatorBound ε T + C * u.bound)
          (frameCompactLetters ε r v T us U) = _
    rw [(frameCompactLetters_budgets ε r v T us U).1, ih]
    rfl

theorem smallFramePrefixTraceBudget_nonneg (ε : ℝ≥0) {T b C : ℝ}
    (hb : 0 ≤ b) (hC : 0 ≤ C) (us : List SmoothAngularRadialWeight) :
    0 ≤ smallFramePrefixTraceBudget ε T b C us := by
  induction us generalizing b C with
  | nil => exact le_rfl
  | cons u us ih =>
    exact add_nonneg (mul_nonneg (mul_nonneg hC (u.commutatorBound ε T).coe_nonneg)
      (frameCompactProductBudget_nonneg us))
      (ih (mul_nonneg hb u.bound.coe_nonneg)
        (add_nonneg (mul_nonneg hb (u.commutatorBound ε T).coe_nonneg)
          (mul_nonneg hC u.bound.coe_nonneg)))

theorem smallFrameSourceProjectionConstant_nonneg (ε : ℝ≥0) {T C : ℝ} (hC : 0 ≤ C)
    (a : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter) :
    0 ≤ smallFrameSourceProjectionConstant ε T C a as :=
  smallFramePrefixTraceBudget_nonneg ε a.weight.bound.coe_nonneg
    (add_nonneg (a.weight.commutatorBound ε T).coe_nonneg
      (mul_nonneg hC a.weight.bound.coe_nonneg)) _

theorem sourceFrameProjectionWord_eq (Ω : Opens (Point d)) (ε : ℝ≥0)
    (r : Point d) (v T : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (as : List SourceFrameCompactLetter)
    (hk : ∀ a ∈ as, a.kind = .position) (U : OrthogonalFrame d) :
    projectionWord (positionProjection Ω)
      (frameCompactLetters ε r v T (as.map (fun a => a.weight)) U) =
        positionProjection Ω * sourceFrameCompactWordOperator Ω v τ hτ ε r as U := by
  induction as with
  | nil =>
    change positionProjection Ω = positionProjection Ω * 1
    exact (mul_one _).symm
  | cons a as ih =>
    have ha := hk a List.mem_cons_self
    have ht := ih (fun b hb => hk b (List.mem_cons_of_mem a hb))
    change positionProjection Ω * (a.weight.symbol ε r v U).operator volume *
      projectionWord (positionProjection Ω)
        (frameCompactLetters ε r v T (as.map (fun b => b.weight)) U) = _
    rw [ht]
    simp only [sourceFrameCompactWordOperator, List.map_cons, List.prod_cons,
      SourceFrameCompactLetter.operator, ha, RadialKernelKind.operator, mul_assoc]

theorem sourceFrameProjectionWord_right (Ω : Opens (Point d)) (ε : ℝ≥0)
    (r : Point d) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (as : List SourceFrameCompactLetter) (hne : as ≠ [])
    (hk : ∀ a ∈ as, a.kind = .position) (U : OrthogonalFrame d) :
    sourceFrameCompactWordOperator Ω v τ hτ ε r as U * positionProjection Ω =
      sourceFrameCompactWordOperator Ω v τ hτ ε r as U := by
  induction as with
  | nil => exact (hne rfl).elim
  | cons a as ih =>
    have ha := hk a List.mem_cons_self
    cases as with
    | nil =>
      simp only [sourceFrameCompactWordOperator, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, SourceFrameCompactLetter.operator,
        ha, RadialKernelKind.operator, mul_assoc, positionProjection_idempotent]
    | cons b bs =>
      have ht := ih (List.cons_ne_nil _ _) (fun x hx => hk x (List.mem_cons_of_mem a hx))
      change (a.operator Ω v τ hτ ε r U *
        sourceFrameCompactWordOperator Ω v τ hτ ε r (b :: bs) U) * positionProjection Ω = _
      rw [mul_assoc, ht]
      rfl

theorem sourceFrameCompactEdges_marked_trace_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a b : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter)
    (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (m : BoundedSymbol (Point d)) (U : OrthogonalFrame d) :
    operatorTrace (m.operator volume * frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCompactEdges (a :: b :: as)) U) =
        operatorTrace (m.operator volume *
          sourceFrameCompactWordOperator Ω v τ hτ ε r (a :: b :: as) U) := by
  let C := ((sourceFrameCompactCutoff (a :: b :: as)).symbol (d := d) v).operator volume
  have hclass := (sourceFrameCompactWord_isTraceClass_of_length Ω hfinite v hτ ε r
    (a :: b :: as) (by simp only [List.length_cons]; omega) U).comp_left (m.operator volume)
  rw [sourceFrameCompactEdges_operator Ω v hτ ε r _ (List.cons_ne_nil _ _) U, ← mul_assoc]
  have hc := operatorTrace_cyclic hclass C
  change operatorTrace (C * (m.operator volume *
    sourceFrameCompactWordOperator Ω v τ hτ ε r _ U)) =
      operatorTrace ((m.operator volume *
        sourceFrameCompactWordOperator Ω v τ hτ ε r _ U) * C) at hc
  rw [← mul_assoc, boundedSymbol_operator_mul_comm volume _ m, mul_assoc,
    sourceFrameCompactWord_cutoff_left Ω v hτ ε r _ (List.cons_ne_nil _ _) U] at hc
  exact hc.symm

theorem smallMultiplier_sourceFrameProjectionTrace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C) (m : BoundedSymbol (Point d))
    (hnm : ‖m.operator volume‖ ≤ η)
    (hmc : IsHilbertSchmidt (positionCommutator Ω m))
    (hcnm : hilbertSchmidtNorm (positionCommutator Ω m) ≤
      η * C * Real.sqrt (relativeHeatMass Ω hfinite))
    (a q : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter)
    (hk : ∀ x ∈ a :: q :: as, x.kind = .position)
    {v t T : ℝ} (hs : ∀ x ∈ a :: q :: as, v + x.weight.radial.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) (U : OrthogonalFrame d) :
    ‖sourceFrameMarkedRelativeTrace Ω v τ hτ ε r m (a :: q :: as) U‖ ≤
      η * smallFrameSourceProjectionConstant ε T C a (q :: as) *
        relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let ws := (q :: as).map (fun x => x.weight)
  let M := m.operator volume * (a.weight.symbol ε r v U).operator volume
  let n := boundedSymbolMul m (frameCompactFreeSymbol ε r v
    ((a :: q :: as).map (fun x => x.weight)) U)
  have ha := a.weight.letter_controlled Ω hfinite hpos hd ε r hr
    (hs a List.mem_cons_self) ht htT hp U
  have hprod := smallMultiplier_mul_controls P (m.operator volume)
    ((a.weight.symbol ε r v U).operator volume) hη zero_le_one a.weight.bound.coe_nonneg
    (by simpa only [mul_one] using hnm) hmc hcnm ha.1 ha.2.1 ha.2.2
  have hls : ∀ u ∈ frameCompactLetters ε r v T ws U,
      ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact x.weight.letter_controlled Ω hfinite hpos hd ε r hr
      (hs x (List.mem_cons_of_mem a hx)) ht htT hp U
  have hsupport : ∀ ξ : Point d,
      (frozenFrequencyRadius 0 ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ → n.symbol ξ = 0 := by
    intro ξ hξ
    have hx : shellX d t ξ < 0 := by
      rw [← frozenXSymbol_zero_eq_shellX]
      exact frozenXSymbol_neg_outside 0 ((d : ℝ) / 2) t ξ hξ
    change m.symbol ξ * ((a.weight.symbol ε r v U).symbol ξ * _) = 0
    rw [a.weight.symbol_supported ε r (hs a List.mem_cons_self) U ξ hx, zero_mul, mul_zero]
  have hfree := supported_positionMultiplier_trace Ω hfinite
    (frozenFrequencyRadius 0 ((d : ℝ) / 2) t) n hsupport
    (boundedSymbol_norm_sq_integrable_of_support n _ (by
      intro ξ hξ
      apply hsupport ξ
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ))
  have heFree : M * projectionFreeProduct (frameCompactLetters ε r v T ws U) =
      n.operator volume := by
    dsimp only [M, n, frameCompactFreeSymbol]
    rw [boundedSymbolMul_operator]
    change _ = m.operator volume * ((boundedSymbolMul (a.weight.symbol ε r v U)
      (frameCompactFreeSymbol ε r v ws U)).operator volume)
    rw [boundedSymbolMul_operator, frameCompactFreeSymbol_operator ε r v T ws U, mul_assoc]
  have hC' : 0 ≤ (a.weight.commutatorBound ε T : ℝ) + C * a.weight.bound :=
    add_nonneg (a.weight.commutatorBound ε T).coe_nonneg
      (mul_nonneg hC a.weight.bound.coe_nonneg)
  have h := smallMultiplier_projectionWord_relativeTrace P
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) hη a.weight.bound.coe_nonneg hC'
    M (by simpa only [one_mul] using hprod.1) hprod.2.1
    (by simpa only [one_mul, SmoothAngularRadialWeight.letter, symbolProjectionLetter, M]
      using hprod.2.2) _ hls (by rw [heFree]; exact hfree.1)
  have heWord : P * M * projectionWord P (frameCompactLetters ε r v T ws U) =
      P * (m.operator volume *
        sourceFrameCompactWordOperator Ω v τ hτ ε r (a :: q :: as) U) := by
    rw [sourceFrameProjectionWord_eq Ω ε r v T hτ (q :: as)
      (fun x hx => hk x (List.mem_cons_of_mem a hx)) U]
    simp only [M, sourceFrameCompactWordOperator, List.map_cons, List.prod_cons,
      SourceFrameCompactLetter.operator, hk a List.mem_cons_self,
      RadialKernelKind.operator, P, mul_assoc]
  have hclass := (sourceFrameCompactWord_isTraceClass_of_length Ω hfinite v hτ ε r
    (a :: q :: as) (by simp only [List.length_cons]; omega) U).comp_left (m.operator volume)
  have heTrace : operatorTrace (P * M *
      projectionWord P (frameCompactLetters ε r v T ws U)) =
        operatorTrace (m.operator volume *
          sourceFrameCompactWordOperator Ω v τ hτ ε r (a :: q :: as) U) := by
    rw [heWord]
    have hc := operatorTrace_cyclic hclass P
    change operatorTrace (P * (m.operator volume *
      sourceFrameCompactWordOperator Ω v τ hτ ε r _ U)) =
        operatorTrace ((m.operator volume *
          sourceFrameCompactWordOperator Ω v τ hτ ε r _ U) * P) at hc
    rw [mul_assoc, sourceFrameProjectionWord_right Ω ε r v hτ _
      (List.cons_ne_nil _ _) hk U] at hc
    exact hc
  have heSymbol (ξ : Point d) : n.symbol ξ =
      m.symbol ξ * scalarFrameWord ε r v (a :: q :: as) U ξ := by
    rw [show n.symbol ξ = m.symbol ξ *
      (frameCompactFreeSymbol ε r v ((a :: q :: as).map (fun x => x.weight)) U).symbol ξ
      from rfl]
    rw [frameCompactFreeSymbol, boundedSymbolProduct_symbol]
    simp only [scalarFrameWord, List.map_map, Function.comp_def]
  have hkind : ∀ x ∈ sourceFrameRadialLetters (a :: q :: as), x.kind = .position := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hk y hy
  rw [heTrace, heFree, hfree.2,
    smallFramePrefixTraceBudget_eq ε r v T _ _ ws U] at h
  simp_rw [heSymbol] at h
  unfold sourceFrameMarkedRelativeTrace
  rw [sourceRadialFreeCoefficient_all_position Ω _ hkind]
  exact h.2

end HighDimensionalNeumannPolya
