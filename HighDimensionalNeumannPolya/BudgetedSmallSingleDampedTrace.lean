module

public import HighDimensionalNeumannPolya.BudgetedSymbolProjectionPaths
public import HighDimensionalNeumannPolya.SmallMultiplierSingleDampedTrace

/-!
The original radial damped kernel paired with arbitrary bounded scalar
coefficients and projections. The small multiplier keeps its factor at any
vertex. No separated expansion is used to estimate the other coefficients.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def budgetedSmallSingleDampedConstant (T C : ℝ)
    (as bs : List (SymbolProjectionPathFactor d)) (z w : CompactRadialProfile) : ℝ :=
  Real.sqrt (radialDampedSquareConstant T z w) * budgetedPathMarkedCommutator C as bs +
    projectionPathProductBudget (symbolProjectionPath as) *
      projectionPathProductBudget (symbolProjectionPath bs) * radialDampedSingleConstant T z w

theorem budgetedSmallSingleDampedConstant_nonneg (T : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (as bs : List (SymbolProjectionPathFactor d)) (z w : CompactRadialProfile) :
    0 ≤ budgetedSmallSingleDampedConstant T C as bs z w :=
  add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (budgetedPathMarkedCommutator_nonneg hC as bs))
    (mul_nonneg (mul_nonneg (projectionPathProductBudget_nonneg _)
      (projectionPathProductBudget_nonneg _)) (radialDampedSingleConstant_nonneg T z w))

set_option maxHeartbeats 800000 in
theorem smallMultiplier_budgetedSingleDampedPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {η : ℝ} (hη : 0 < η) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, ‖m.symbol ξ‖ ≤ η) (C : ℝ≥0)
    (hmc : IsHilbertSchmidt (positionCommutator Ω m))
    (hcnm : hilbertSchmidtNorm (positionCommutator Ω m) ≤
      η * C * Real.sqrt (relativeHeatMass Ω hfinite))
    (as bs : List (SymbolProjectionPathFactor d))
    (hc : ∀ a ∈ as ++ bs, SymbolProjectionPathControlled Ω (relativeHeatMass Ω hfinite) a)
    (hprojection : projectionPathHasProjection (symbolProjectionPath (as ++ bs)) = true)
    (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let P := positionProjection Ω
    let Y := projectionPathWord P (symbolProjectionPath as)
    let Z := projectionPathWord P (symbolProjectionPath bs)
    let S := radialDampedOperator Ω v z w τ hτ
    IsTraceClass (S * (Y * m.operator volume * Z)) ∧
      ‖operatorTrace (S * (Y * m.operator volume * Z))‖ ≤
        η * budgetedSmallSingleDampedConstant T C as bs z w * relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let mn := normalizedSmallSymbol m hη hm
  let l := symbolProjectionLetter mn C
  let us := symbolProjectionPath as
  let vs := symbolProjectionPath bs
  let ps := us ++ .letter l :: vs
  let n := boundedSymbolMul (symbolProjectionPathFreeSymbol as)
    (boundedSymbolMul mn (symbolProjectionPathFreeSymbol bs))
  let S := radialDampedOperator Ω v z w τ hτ
  have hl := normalizedSmallSymbol_letter_controlled Ω m hη hm C
    (relativeHeatMass Ω hfinite) hmc hcnm
  have hus := symbolProjectionPath_controlled Ω (relativeHeatMass Ω hfinite) as
    (fun a ha => hc a (List.mem_append_left bs ha))
  have hvs := symbolProjectionPath_controlled Ω (relativeHeatMass Ω hfinite) bs
    (fun a ha => hc a (List.mem_append_right as ha))
  have hps : ∀ a ∈ ps, ProjectionPathControlled P (relativeHeatMass Ω hfinite) a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hus a ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hl
      · exact hvs a ha
  have hpp : projectionPathHasProjection ps = true := by
    rw [symbolProjectionPath_append, projectionPathHasProjection_append] at hprojection
    rw [projectionPathHasProjection_append]
    exact hprojection
  have heFree : projectionPathFreeProduct ps = n.operator volume := by
    rw [projectionPathFreeProduct_append]
    change projectionPathFreeProduct us * (mn.operator volume * projectionPathFreeProduct vs) = _
    dsimp only [n]
    rw [boundedSymbolMul_operator, boundedSymbolMul_operator,
      symbolProjectionPathFreeSymbol_operator, symbolProjectionPathFreeSymbol_operator]
  have hn : (n.bound : ℝ) = projectionPathProductBudget us * projectionPathProductBudget vs := by
    change (((symbolProjectionPathFreeSymbol as).bound *
      (mn.bound * (symbolProjectionPathFreeSymbol bs).bound) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, NNReal.coe_mul, symbolProjectionPathFreeSymbol_bound,
      symbolProjectionPathFreeSymbol_bound]
    change _ * (1 * _) = _
    rw [one_mul]
  have hS := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w hz hw ht htT hp hτ
  have hclass := (radialDampedOperator_trace_zero Ω hfinite z w hz hw hτ).1
  have hfree := radialDamped_weighted_projection_trace_le Ω hfinite hpos hd n z w hz hw ht htT hp hτ
  have heTrace : operatorTrace (S * (P * projectionPathFreeProduct ps)) =
      operatorTrace (P * n.operator volume * S) := by
    rw [heFree]
    exact (operatorTrace_cyclic hclass (P * n.operator volume)).symm
  have h := onePositionFactor_projectionPath_trace_le P
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) (Real.sqrt_nonneg _)
    ps hps hpp hS.1 hS.2 (hclass.comp_right _) (heTrace.symm ▸ hfree.2)
  have heBudget : projectionPathCommutatorBudget ps = budgetedPathMarkedCommutator C as bs :=
    budgetedPathMarkedCommutator_eq C as bs mn rfl
  have heWord : projectionPathWord P ps =
      projectionPathWord P us * mn.operator volume * projectionPathWord P vs := by
    rw [projectionPathWord_append]
    change projectionPathWord P us * (mn.operator volume * projectionPathWord P vs) = _
    rw [mul_assoc]
  rw [heWord, heBudget, hn] at h
  have he : S * (projectionPathWord P us * m.operator volume * projectionPathWord P vs) =
      (η : ℂ) • (S * (projectionPathWord P us * mn.operator volume * projectionPathWord P vs)) := by
    rw [← normalizedSmallSymbol_scale_operator m hη hm]
    simp only [mn, smul_mul_assoc, mul_smul_comm]
  refine ⟨he ▸ h.1.smul _, ?_⟩
  change ‖operatorTrace (S * (projectionPathWord P us * m.operator volume *
    projectionPathWord P vs))‖ ≤ _
  rw [he, operatorTrace_smul h.1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  exact (mul_le_mul_of_nonneg_left h.2 hη.le).trans_eq (by
    dsimp only [budgetedSmallSingleDampedConstant]
    ring)

end HighDimensionalNeumannPolya
