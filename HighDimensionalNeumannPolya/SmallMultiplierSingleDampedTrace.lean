module

public import HighDimensionalNeumannPolya.ProjectionWordConcatenation
public import HighDimensionalNeumannPolya.WeightedSinglePositionProfileTrace

/-!
One original compact damped factor and a nonradial small mark at any
vertex of the remaining compact projection word. The single-kernel
free trace is proved from the actual two-kernel integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def frameMarkedCommutatorBudget (ε : ℝ≥0) (T C : ℝ)
    (us vs : List SmoothAngularRadialWeight) : ℝ :=
  frameCompactCommutatorBudget ε T us * frameCompactProductBudget vs +
    frameCompactProductBudget us *
      (frameCompactCommutatorBudget ε T vs + C * frameCompactProductBudget vs)

def smallFrameSingleDampedConstant (ε : ℝ≥0) (T C : ℝ)
    (us vs : List SmoothAngularRadialWeight) (z w : CompactRadialProfile) : ℝ :=
  2 * Real.sqrt (radialDampedSquareConstant T z w) * frameMarkedCommutatorBudget ε T C us vs +
    frameCompactProductBudget us * frameCompactProductBudget vs * radialDampedSingleConstant T z w

theorem frameMarkedCommutatorBudget_nonneg (ε : ℝ≥0) {T C : ℝ} (hC : 0 ≤ C)
    (us vs : List SmoothAngularRadialWeight) :
    0 ≤ frameMarkedCommutatorBudget ε T C us vs :=
  add_nonneg
    (mul_nonneg (frameCompactCommutatorBudget_nonneg ε T us) (frameCompactProductBudget_nonneg vs))
    (mul_nonneg (frameCompactProductBudget_nonneg us)
      (add_nonneg (frameCompactCommutatorBudget_nonneg ε T vs)
        (mul_nonneg hC (frameCompactProductBudget_nonneg vs))))

theorem smallFrameSingleDampedConstant_nonneg (ε : ℝ≥0) {T C : ℝ} (hC : 0 ≤ C)
    (us vs : List SmoothAngularRadialWeight) (z w : CompactRadialProfile) :
    0 ≤ smallFrameSingleDampedConstant ε T C us vs z w :=
  add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (frameMarkedCommutatorBudget_nonneg ε hC us vs))
    (mul_nonneg (mul_nonneg (frameCompactProductBudget_nonneg us) (frameCompactProductBudget_nonneg vs))
      (radialDampedSingleConstant_nonneg T z w))

variable {d : ℕ}

theorem frameCompactFreeSymbol_bound (ε : ℝ≥0) (r : Point d) (v : ℝ)
    (us : List SmoothAngularRadialWeight) (U : OrthogonalFrame d) :
    ((frameCompactFreeSymbol ε r v us U).bound : ℝ) = frameCompactProductBudget us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    change (((u.symbol ε r v U).bound * (frameCompactFreeSymbol ε r v us U).bound : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, ih]
    rfl

theorem radialDamped_weighted_projection_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (m : BoundedSymbol (Point d)) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (positionProjection Ω * m.operator volume * radialDampedOperator Ω v z w τ hτ) ∧
      ‖operatorTrace (positionProjection Ω * m.operator volume *
        radialDampedOperator Ω v z w τ hτ)‖ ≤
          m.bound * radialDampedSingleConstant T z w * relativeHeatMass Ω hfinite := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  have h := supportedProfile_weighted_projection_trace_heat_le Ω hfinite hpos hd m hτ
    (z.physical_smooth v) (w.physical_smooth v) (z.physical_supported hz) (w.physical_supported hw)
    z.polynomialBound_nonneg w.polynomialBound_nonneg (z.physical_control v t)
    (w.physical_control v t) ht htT hp' e he .damped
  rw [radialDampedOperator_eq_supported Ω z w hz hw hτ]
  refine ⟨h.1, h.2.trans_eq ?_⟩
  unfold radialDampedSingleConstant
  simp only [PositionKernelKind.amplitude, PositionKernelKind.degree, mul_one]
  ring

set_option maxHeartbeats 800000 in
theorem smallMultiplier_singleDampedFrameWord_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {η : ℝ} (hη : 0 < η) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, ‖m.symbol ξ‖ ≤ η) (C : ℝ≥0)
    (hmc : IsHilbertSchmidt (positionCommutator Ω m))
    (hcnm : hilbertSchmidtNorm (positionCommutator Ω m) ≤
      η * C * Real.sqrt (relativeHeatMass Ω hfinite))
    (us vs : List SmoothAngularRadialWeight) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hs : ∀ u ∈ us ++ vs, v + u.radial.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) (U : OrthogonalFrame d) :
    let P := positionProjection Ω
    let Y := projectionWord P (frameCompactLetters ε r v T us U)
    let Z := projectionWord P (frameCompactLetters ε r v T vs U)
    let S := radialDampedOperator Ω v z w τ hτ
    IsTraceClass (S * (Y * m.operator volume * Z)) ∧
      ‖operatorTrace (S * (Y * m.operator volume * Z))‖ ≤
        η * smallFrameSingleDampedConstant ε T C us vs z w * relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let mn := normalizedSmallSymbol m hη hm
  let l := symbolProjectionLetter mn C
  let ls := frameCompactLetters ε r v T us U
  let rs := frameCompactLetters ε r v T vs U
  let n := boundedSymbolMul (frameCompactFreeSymbol ε r v us U)
    (boundedSymbolMul mn (frameCompactFreeSymbol ε r v vs U))
  let S := radialDampedOperator Ω v z w τ hτ
  have hl := normalizedSmallSymbol_letter_controlled Ω m hη hm C
    (relativeHeatMass Ω hfinite) hmc hcnm
  have hls : ∀ u ∈ ls, ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    exact a.letter_controlled Ω hfinite hpos hd ε r hr
      (hs a (List.mem_append_left vs ha)) ht htT hp U
  have hrs : ∀ u ∈ rs, ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    exact a.letter_controlled Ω hfinite hpos hd ε r hr
      (hs a (List.mem_append_right us ha)) ht htT hp U
  have hc : ∀ u ∈ ls ++ l :: rs, ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hls u hu
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact hl
      · exact hrs u hu
  have hS := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w hz hw ht htT hp hτ
  have hfree := radialDamped_weighted_projection_trace_le Ω hfinite hpos hd n z w hz hw ht htT hp hτ
  have heFree : projectionFreeProduct (ls ++ l :: rs) = n.operator volume := by
    rw [projectionFreeProduct_append]
    change projectionFreeProduct ls * (mn.operator volume * projectionFreeProduct rs) = _
    dsimp only [n]
    rw [boundedSymbolMul_operator, boundedSymbolMul_operator,
      frameCompactFreeSymbol_operator ε r v T us U,
      frameCompactFreeSymbol_operator ε r v T vs U]
  have hn : (n.bound : ℝ) = frameCompactProductBudget us * frameCompactProductBudget vs := by
    change (((frameCompactFreeSymbol ε r v us U).bound *
      (mn.bound * (frameCompactFreeSymbol ε r v vs U).bound) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, NNReal.coe_mul, frameCompactFreeSymbol_bound,
      frameCompactFreeSymbol_bound]
    change frameCompactProductBudget us * (1 * frameCompactProductBudget vs) = _
    rw [one_mul]
  have heTrace : operatorTrace (S * (P * projectionFreeProduct (ls ++ l :: rs))) =
      operatorTrace (P * n.operator volume * S) := by
    rw [heFree]
    have hclass := (radialDampedOperator_trace_zero Ω hfinite z w hz hw hτ).1
    have h := operatorTrace_cyclic hclass (P * n.operator volume)
    exact h.symm
  have h := onePositionFactor_projectionWord_trace_le P
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) (Real.sqrt_nonneg _) (ls ++ l :: rs) hc hS.1 hS.2
    ((radialDampedOperator_trace_zero Ω hfinite z w hz hw hτ).1.comp_right _)
    (heTrace.symm ▸ hfree.2)
  have heWord : projectionWord P (ls ++ l :: rs) =
      projectionWord P ls * mn.operator volume * projectionWord P rs := by
    rw [projectionWord_append P (positionProjection_idempotent Ω)]
    change projectionWord P ls * (P * mn.operator volume * projectionWord P rs) = _
    rw [← mul_assoc, ← mul_assoc, projectionWord_right P (positionProjection_idempotent Ω)]
  have heBudget : projectionCommutatorBudget (ls ++ l :: rs) =
      frameMarkedCommutatorBudget ε T C us vs := by
    rw [markedProjectionCommutatorBudget_eq l rfl]
    dsimp only [markedProjectionCommutatorBudget]
    rw [(frameCompactLetters_budgets ε r v T us U).1,
      (frameCompactLetters_budgets ε r v T us U).2,
      (frameCompactLetters_budgets ε r v T vs U).1,
      (frameCompactLetters_budgets ε r v T vs U).2]
    rfl
  rw [heWord, heBudget, hn] at h
  have he : S * (projectionWord P ls * m.operator volume * projectionWord P rs) =
      (η : ℂ) • (S * (projectionWord P ls * mn.operator volume * projectionWord P rs)) := by
    rw [← normalizedSmallSymbol_scale_operator m hη hm]
    simp only [mn, smul_mul_assoc, mul_smul_comm]
  refine ⟨he ▸ h.1.smul _, ?_⟩
  change ‖operatorTrace (S * (projectionWord P ls * m.operator volume * projectionWord P rs))‖ ≤ _
  rw [he, operatorTrace_smul h.1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  exact (mul_le_mul_of_nonneg_left h.2 hη.le).trans_eq (by
    dsimp only [smallFrameSingleDampedConstant]
    ring)

end HighDimensionalNeumannPolya
