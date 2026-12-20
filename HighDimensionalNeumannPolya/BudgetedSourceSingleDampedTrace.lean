module

public import HighDimensionalNeumannPolya.BudgetedSourcePositionPaths

/-!
Actual arbitrary scalar source coefficients with exactly one damped kernel.
Rotating the original compact cyclic representative keeps the small mark at
its actual vertex, and the relative free coefficient vanishes exactly.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem budgetedSourceFreeCoefficient_of_damped_mem (Ω : Opens (Point d))
    (as : List (BudgetedSourceLetter d)) (q : BudgetedSourceLetter d)
    (hq : q ∈ as) (hk : q.kind = .damped) :
    budgetedSourceFreeCoefficient Ω as = 0 := by
  have hz : (as.map (fun a => a.kind.freeScalar)).prod = 0 := by
    apply List.prod_eq_zero_iff.mpr
    exact List.mem_map.mpr ⟨q, hq, by rw [hk]; rfl⟩
  unfold budgetedSourceFreeCoefficient
  rw [hz, mul_zero]

set_option maxHeartbeats 800000 in
theorem smallMultiplier_budgetedSourceSingleDamped_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {η : ℝ} (hη : 0 < η) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, ‖m.symbol ξ‖ ≤ η) (D : ℝ≥0)
    (hmc : IsHilbertSchmidt (positionCommutator Ω m))
    (hcnm : hilbertSchmidtNorm (positionCommutator Ω m) ≤
      η * D * Real.sqrt (relativeHeatMass Ω hfinite))
    (C : CompactRadialProfile) (q : BudgetedSourceLetter d)
    (before after : List (BudgetedSourceLetter d)) (hne : before ++ after ≠ [])
    (hk : q.kind = .damped) (hkind : ∀ a ∈ before ++ after, a.kind = .position)
    {v t T : ℝ} (hCt : v + C.radius ≤ t)
    (hC : ∀ a ∈ before ++ q :: after, ∀ ξ,
      (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ = a.weight.symbol.symbol ξ)
    (hc : ∀ a ∈ before ++ q :: after,
      ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite) a.weight.letter)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    ‖budgetedSourceMarkedRelativeTrace Ω τ hτ m (before ++ q :: after)‖ ≤
      η * budgetedSmallSingleDampedConstant T D
        (budgetedSourcePositionPath C v T after)
        (budgetedSourcePositionPath C v T before ++ [.multiplier q.weight]) C C *
          relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let S := radialDampedOperator Ω v C C τ hτ
  let us := budgetedSourcePositionPath C v T after
  let vs := budgetedSourcePositionPath C v T before ++ [.multiplier q.weight]
  have hbefore : ∀ a ∈ before,
      ProjectionLetterControlled P (relativeHeatMass Ω hfinite) a.weight.letter :=
    fun a ha => hc a (List.mem_append_left _ ha)
  have hafter : ∀ a ∈ after,
      ProjectionLetterControlled P (relativeHeatMass Ω hfinite) a.weight.letter :=
    fun a ha => hc a (List.mem_append_right before (List.mem_cons_of_mem q ha))
  have hqmem : q ∈ before ++ q :: after :=
    List.mem_append_right before List.mem_cons_self
  have hcontrols : ∀ a ∈ us ++ vs,
      SymbolProjectionPathControlled Ω (relativeHeatMass Ω hfinite) a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact budgetedSourcePositionPath_controlled Ω hfinite hpos hd C hCt ht htT hp
        after hafter a ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact budgetedSourcePositionPath_controlled Ω hfinite hpos hd C hCt ht htT hp
          before hbefore a ha
      · have he : a = .multiplier q.weight := List.mem_singleton.mp ha
        subst a
        exact (hc q hqmem).2
  have hprojection : projectionPathHasProjection (symbolProjectionPath (us ++ vs)) = true := by
    rw [symbolProjectionPath_append, projectionPathHasProjection_append]
    by_cases ha : after = []
    · have hb : before ≠ [] := by intro hb; exact hne (by rw [ha, hb]; rfl)
      dsimp only [us, vs]
      rw [symbolProjectionPath_append, projectionPathHasProjection_append,
        budgetedSourcePositionPath_hasProjection C v T before hb]
      simp only [Bool.true_or, Bool.or_true]
    · rw [budgetedSourcePositionPath_hasProjection C v T after ha]
      rfl
  have h := smallMultiplier_budgetedSingleDampedPath_trace_le Ω hfinite hpos hd hη m hm D hmc hcnm
    us vs hcontrols hprojection C C hCt hCt ht htT hp hτ
  have hop : q.operator Ω τ hτ * (C.symbol v).operator volume =
      q.weight.symbol.operator volume * S := by
    have hcut : q.weight.symbol.operator volume * (C.symbol v).operator volume =
        q.weight.symbol.operator volume := by
      rw [boundedSymbol_operator_mul_comm volume q.weight.symbol (C.symbol v),
        ← boundedSymbolMul_operator]
      exact BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (hC q hqmem)
    change q.weight.symbol.operator volume * q.kind.operator Ω τ hτ * _ =
      q.weight.symbol.operator volume * ((C.symbol v).operator volume *
        dampedPositionOperator Ω τ hτ * (C.symbol v).operator volume)
    rw [hk]
    change _ = q.weight.symbol.operator volume * ((C.symbol v).operator volume *
      RadialKernelKind.operator Ω τ hτ .damped * (C.symbol v).operator volume)
    simp only [← mul_assoc, hcut]
  have heWord : S * (projectionPathWord P (symbolProjectionPath us) * m.operator volume *
      projectionPathWord P (symbolProjectionPath vs)) =
      S * (budgetedSourceCompactWordOperator Ω v τ hτ C after * m.operator volume *
        budgetedSourceCompactWordOperator Ω v τ hτ C before * q.weight.symbol.operator volume) := by
    rw [symbolProjectionPath_append, projectionPathWord_append]
    change S * (projectionPathWord P (symbolProjectionPath us) * m.operator volume *
      (projectionPathWord P (symbolProjectionPath (budgetedSourcePositionPath C v T before)) *
        (q.weight.symbol.operator volume * 1))) = _
    rw [mul_one, budgetedSourcePositionPath_operator Ω v T τ hτ C after
      (fun a ha => hkind a (List.mem_append_right before ha)),
      budgetedSourcePositionPath_operator Ω v T τ hτ C before
        (fun a ha => hkind a (List.mem_append_left after ha))]
    simp only [mul_assoc]
  have hS := (radialDampedOperator_trace_zero Ω hfinite C C hCt hCt hτ).1
  have heTrace : operatorTrace (m.operator volume *
      budgetedSourceCompactWordOperator Ω v τ hτ C (before ++ q :: after)) =
      operatorTrace (S * (budgetedSourceCompactWordOperator Ω v τ hτ C after * m.operator volume *
        budgetedSourceCompactWordOperator Ω v τ hτ C before * q.weight.symbol.operator volume)) := by
    rw [budgetedSourceCompactWordOperator_append]
    change operatorTrace (m.operator volume *
      (budgetedSourceCompactWordOperator Ω v τ hτ C before *
        (q.operator Ω τ hτ * (C.symbol v).operator volume *
          budgetedSourceCompactWordOperator Ω v τ hτ C after))) = _
    rw [hop]
    have hcyc := operatorTrace_cyclic
      (hS.comp_right (budgetedSourceCompactWordOperator Ω v τ hτ C after))
      (m.operator volume * budgetedSourceCompactWordOperator Ω v τ hτ C before *
        q.weight.symbol.operator volume)
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hcyc
  have hlen : 2 ≤ (before ++ q :: after).length := by
    have h := List.length_pos_iff.mpr hne
    simp only [List.length_append, List.length_cons] at h ⊢
    omega
  unfold budgetedSourceMarkedRelativeTrace
  rw [budgetedSourceFreeCoefficient_of_damped_mem Ω _ q hqmem hk, zero_mul, sub_zero,
    ← budgetedSourceCompactWordOperator_marked_trace_eq_of_length Ω hfinite v τ hτ C _ hlen hC m,
    heTrace, ← heWord]
  exact h.2

end HighDimensionalNeumannPolya
