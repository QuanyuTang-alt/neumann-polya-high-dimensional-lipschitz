module

public import HighDimensionalNeumannPolya.CompactDampedWeightedTrace
public import HighDimensionalNeumannPolya.ProjectionPathConcatenation

/-!
A small nonradial mark at an arbitrary vertex of the actual compact
complementary path of one damped edge. Every original endpoint remains.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def smallCompactDampedPathConstant (ε : ℝ≥0) (T C : ℝ) (s : FrameCompactEdge)
    (before after : List FrameCompactEdge) : ℝ :=
  s.dampedNormConstant T * frameMarkedCommutatorBudget ε T C
    (frameCompactWordWeights before) (frameCompactWordWeights after) +
      frameCompactProductBudget (frameCompactWordWeights before) *
        frameCompactProductBudget (frameCompactWordWeights after) * s.dampedSingleConstant ε T

theorem smallCompactDampedPathConstant_nonneg (ε : ℝ≥0) {T C : ℝ} (hC : 0 ≤ C)
    (s : FrameCompactEdge) (before after : List FrameCompactEdge) :
    0 ≤ smallCompactDampedPathConstant ε T C s before after :=
  add_nonneg (mul_nonneg (s.dampedNormConstant_nonneg T)
    (frameMarkedCommutatorBudget_nonneg ε hC _ _))
      (mul_nonneg (mul_nonneg (frameCompactProductBudget_nonneg _)
        (frameCompactProductBudget_nonneg _)) (s.dampedSingleConstant_nonneg ε T))

variable {d : ℕ}

set_option maxHeartbeats 800000 in
theorem smallMultiplier_compactDampedProjectionPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {η : ℝ} (hη : 0 < η) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, ‖m.symbol ξ‖ ≤ η) (C : ℝ≥0)
    (hmc : IsHilbertSchmidt (positionCommutator Ω m))
    (hcnm : hilbertSchmidtNorm (positionCommutator Ω m) ≤
      η * C * Real.sqrt (relativeHeatMass Ω hfinite))
    (s : FrameCompactEdge) (hk : s.kind = .damped) (before after : List FrameCompactEdge)
    (hne : before ++ after ≠ []) (hkind : ∀ x ∈ before ++ after, x.kind = .position)
    {v t T : ℝ} (hs : s.Enclosed v t) (hpaths : ∀ x ∈ before ++ after, x.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) (U : OrthogonalFrame d) :
    let S := s.operator Ω v τ hτ ε r U
    let Y := frameCompactWordOperator Ω v τ hτ ε r before U
    let Z := frameCompactWordOperator Ω v τ hτ ε r after U
    IsTraceClass (S * (Y * m.operator volume * Z)) ∧
      ‖operatorTrace (S * (Y * m.operator volume * Z))‖ ≤
        η * smallCompactDampedPathConstant ε T C s before after * relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let mn := normalizedSmallSymbol m hη hm
  let l := symbolProjectionLetter mn C
  let us := frameCompactPositionPath ε r v T before U
  let vs := frameCompactPositionPath ε r v T after U
  let ps := us ++ .letter l :: vs
  let n := boundedSymbolMul (frameCompactFreeSymbol ε r v (frameCompactWordWeights before) U)
    (boundedSymbolMul mn (frameCompactFreeSymbol ε r v (frameCompactWordWeights after) U))
  let S := s.operator Ω v τ hτ ε r U
  have hl := normalizedSmallSymbol_letter_controlled Ω m hη hm C
    (relativeHeatMass Ω hfinite) hmc hcnm
  have hbefore : ∀ x ∈ before, x.Enclosed v t :=
    fun x hx => hpaths x (List.mem_append_left after hx)
  have hafter : ∀ x ∈ after, x.Enclosed v t :=
    fun x hx => hpaths x (List.mem_append_right before hx)
  have hc : ∀ x ∈ ps, ProjectionPathControlled P (relativeHeatMass Ω hfinite) x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact frameCompactPositionPath_controlled Ω hfinite hpos hd ε r hr before hbefore
        ht htT hp U x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hl
      · exact frameCompactPositionPath_controlled Ω hfinite hpos hd ε r hr after hafter
          ht htT hp U x hx
  have hprojection : projectionPathHasProjection ps = true := by
    rw [projectionPathHasProjection_append]
    change (projectionPathHasProjection (frameCompactPositionPath ε r v T before U) ||
      projectionPathHasProjection (frameCompactPositionPath ε r v T after U)) = true
    by_cases hb : before = []
    · have ha : after ≠ [] := by intro ha; exact hne (by rw [hb, ha]; rfl)
      rw [hb, show projectionPathHasProjection (frameCompactPositionPath ε r v T [] U) = false
        from rfl]
      change false || projectionPathHasProjection vs = true
      rw [frameCompactPositionPath_hasProjection ε r v T after ha U]
      rfl
    · rw [frameCompactPositionPath_hasProjection ε r v T before hb U]
      rfl
  have heFree : projectionPathFreeProduct ps = n.operator volume := by
    rw [projectionPathFreeProduct_append]
    change projectionPathFreeProduct us * (mn.operator volume * projectionPathFreeProduct vs) = _
    rw [frameCompactPositionPath_free ε r v T before U,
      frameCompactPositionPath_free ε r v T after U]
    dsimp only [n]
    rw [boundedSymbolMul_operator, boundedSymbolMul_operator]
  have hn : (n.bound : ℝ) = frameCompactProductBudget (frameCompactWordWeights before) *
      frameCompactProductBudget (frameCompactWordWeights after) := by
    change (((frameCompactFreeSymbol ε r v (frameCompactWordWeights before) U).bound *
      (mn.bound * (frameCompactFreeSymbol ε r v (frameCompactWordWeights after) U).bound)
        : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, NNReal.coe_mul, frameCompactFreeSymbol_bound, frameCompactFreeSymbol_bound]
    change _ * (1 * _) = _
    rw [one_mul]
  have hS := s.damped_hilbertSchmidtNorm_le Ω hfinite hpos hd ε r hk hs ht htT hp hτ U
  have hclass := s.isTraceClass Ω hfinite hs hτ ε r U
  have hfree := s.damped_weighted_projection_trace_le Ω hfinite hpos hd ε r hr n hk hs ht htT hp hτ U
  have heTrace : operatorTrace (S * (P * projectionPathFreeProduct ps)) =
      operatorTrace (P * n.operator volume * S) := by
    rw [heFree]
    exact (operatorTrace_cyclic hclass (P * n.operator volume)).symm
  have h := onePositionFactor_projectionPath_trace_le P
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) (s.dampedNormConstant_nonneg T)
    ps hc hprojection hS.1 hS.2 (hclass.comp_right _) (heTrace.symm ▸ hfree.2)
  have heBudget : projectionPathCommutatorBudget ps =
      frameMarkedCommutatorBudget ε T C (frameCompactWordWeights before)
        (frameCompactWordWeights after) := by
    rw [projectionPathCommutatorBudget_append]
    change projectionPathProductBudget us *
        (1 * projectionPathCommutatorBudget vs + C * projectionPathProductBudget vs) +
      projectionPathCommutatorBudget us * (1 * projectionPathProductBudget vs) = _
    rw [one_mul, one_mul, (frameCompactPositionPath_budgets ε r v T before U).1,
      (frameCompactPositionPath_budgets ε r v T before U).2,
      (frameCompactPositionPath_budgets ε r v T after U).1,
      (frameCompactPositionPath_budgets ε r v T after U).2]
    unfold frameMarkedCommutatorBudget
    ring
  have heWord : projectionPathWord P ps =
      frameCompactWordOperator Ω v τ hτ ε r before U * mn.operator volume *
        frameCompactWordOperator Ω v τ hτ ε r after U := by
    rw [projectionPathWord_append]
    change projectionPathWord P us * (mn.operator volume * projectionPathWord P vs) = _
    rw [frameCompactPositionPath_operator Ω v T hτ ε r before
      (fun x hx => hkind x (List.mem_append_left after hx)) U,
      frameCompactPositionPath_operator Ω v T hτ ε r after
        (fun x hx => hkind x (List.mem_append_right before hx)) U, ← mul_assoc]
  rw [heWord, heBudget, hn] at h
  have he : S * (frameCompactWordOperator Ω v τ hτ ε r before U * m.operator volume *
      frameCompactWordOperator Ω v τ hτ ε r after U) =
        (η : ℂ) • (S * (frameCompactWordOperator Ω v τ hτ ε r before U * mn.operator volume *
          frameCompactWordOperator Ω v τ hτ ε r after U)) := by
    rw [← normalizedSmallSymbol_scale_operator m hη hm]
    simp only [mn, smul_mul_assoc, mul_smul_comm]
  refine ⟨he ▸ h.1.smul _, ?_⟩
  change ‖operatorTrace (S * (frameCompactWordOperator Ω v τ hτ ε r before U * m.operator volume *
    frameCompactWordOperator Ω v τ hτ ε r after U))‖ ≤ _
  rw [he, operatorTrace_smul h.1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  exact (mul_le_mul_of_nonneg_left h.2 hη.le).trans_eq (by
    dsimp only [smallCompactDampedPathConstant]
    ring)

end HighDimensionalNeumannPolya
