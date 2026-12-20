module

public import HighDimensionalNeumannPolya.BudgetedSourceScalarBudgets

/-!
A fixed scalar budget list and the original radial cutoff determine one
relative trace constant before all dimensions and all coefficient symbols.
Every finite position/damped mixture is covered.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem budgetedSourceLetters_split (as : List (BudgetedSourceLetter d))
    (before after : List SourceCoefficientBudget) (q : SourceCoefficientBudget)
    (h : as.map BudgetedSourceLetter.budget = before ++ q :: after) :
    ∃ bs a cs, as = bs ++ a :: cs ∧ bs.map BudgetedSourceLetter.budget = before ∧
      a.budget = q ∧ cs.map BudgetedSourceLetter.budget = after := by
  obtain ⟨bs, acs, hword, hb, hacs⟩ := List.map_eq_append_iff.mp h
  obtain ⟨a, cs, hacs', ha, hcs⟩ := List.map_eq_cons_iff.mp hacs
  exact ⟨bs, a, cs, hacs' ▸ hword, hb, ha, hcs⟩

theorem smallTrace_bound_enlarge_constant {η K L B : ℝ}
    (hη : 0 ≤ η) (hB : 0 ≤ B) (hKL : K ≤ L) {z : ℂ}
    (h : ‖z‖ ≤ η * K * B) : ‖z‖ ≤ η * L * B :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKL hη) hB)

set_option maxHeartbeats 1200000 in
theorem exists_budgetedSourceTrace_constant (C : CompactRadialProfile) (T : ℝ)
    (D τ : ℝ≥0) (hτ : 0 < τ) (us : List SourceCoefficientBudget) (hn : 2 ≤ us.length) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ, ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → 4 ≤ d →
      ∀ as : List (BudgetedSourceLetter d), as.map BudgetedSourceLetter.budget = us →
      ∀ η : ℝ, 0 < η → ∀ m : BoundedSymbol (Point d),
      (∀ ξ, ‖m.symbol ξ‖ ≤ η) →
      IsHilbertSchmidt (positionCommutator Ω m) →
      hilbertSchmidtNorm (positionCommutator Ω m) ≤
        η * D * Real.sqrt (relativeHeatMass Ω hfinite) →
      ∀ v t : ℝ, v + C.radius ≤ t →
      (∀ a ∈ as, ∀ ξ, (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ =
        a.weight.symbol.symbol ξ) →
      (∀ a ∈ as, ProjectionLetterControlled (positionProjection Ω)
        (relativeHeatMass Ω hfinite) a.weight.letter) →
      0 ≤ t → t ≤ T → 2 * |t| ≤ (d : ℝ) / 2 →
      ‖budgetedSourceMarkedRelativeTrace Ω τ hτ m as‖ ≤
        η * K * relativeHeatMass Ω hfinite := by
  classical
  by_cases hdamped : ∃ q ∈ us, q.kind = .damped
  · obtain ⟨q, hqmem, hq⟩ := hdamped
    obtain ⟨before, after, hword⟩ := List.mem_iff_append.mp hqmem
    by_cases hsecond : ∃ s ∈ before ++ after, s.kind = .damped
    · obtain ⟨s, hsmem, hs⟩ := hsecond
      rcases List.mem_append.mp hsmem with hsmem | hsmem
      · obtain ⟨b₀, b₁, hb⟩ := List.mem_iff_append.mp hsmem
        let K := sourceCoefficientSmallTwoBudget τ T C s q b₀ b₁ after
        refine ⟨max K 0, le_max_right _ _, ?_⟩
        intro d Ω hfinite hpos hd as has η hη m hm _ _ v t hCt hC _ ht htT hp
        obtain ⟨bs, a, cs, has', hbs, ha, hcs⟩ :=
          budgetedSourceLetters_split as before after q (has.trans hword)
        obtain ⟨bs₀, b, bs₁, hbs', hbs₀, hb', hbs₁⟩ :=
          budgetedSourceLetters_split bs b₀ b₁ s (hbs.trans hb)
        have he : as = bs₀ ++ b :: (bs₁ ++ a :: cs) := by
          rw [has', hbs']
          simp only [List.append_assoc, List.cons_append]
        have hC' : ∀ x ∈ bs₀ ++ b :: (bs₁ ++ a :: cs), ∀ ξ,
            (C.symbol v).symbol ξ * x.weight.symbol.symbol ξ = x.weight.symbol.symbol ξ := he ▸ hC
        have hk₁ : b.kind = .damped := (congrArg SourceCoefficientBudget.kind hb').trans hs
        have hk₂ : a.kind = .damped := (congrArg SourceCoefficientBudget.kind ha).trans hq
        have h := smallMultiplier_budgetedSourceTwoDamped_trace_le Ω hfinite hpos hd hη m hm
          C b a bs₀ bs₁ cs hk₁ hk₂ hCt hC' ht htT hp hτ
        rw [sourceCoefficient_smallTwo_budget, hb', ha, hbs₀, hbs₁, hcs, ← he] at h
        exact smallTrace_bound_enlarge_constant hη.le (relativeHeatMass_nonneg Ω hfinite hpos hd)
          (le_max_left K 0) h
      · obtain ⟨a₀, a₁, ha'⟩ := List.mem_iff_append.mp hsmem
        let K := sourceCoefficientSmallTwoBudget τ T C q s before a₀ a₁
        refine ⟨max K 0, le_max_right _ _, ?_⟩
        intro d Ω hfinite hpos hd as has η hη m hm _ _ v t hCt hC _ ht htT hp
        obtain ⟨bs, a, cs, has', hbs, ha, hcs⟩ :=
          budgetedSourceLetters_split as before after q (has.trans hword)
        obtain ⟨cs₀, b, cs₁, hcs', hcs₀, hb, hcs₁⟩ :=
          budgetedSourceLetters_split cs a₀ a₁ s (hcs.trans ha')
        have he : as = bs ++ a :: (cs₀ ++ b :: cs₁) := by rw [has', hcs']
        have hC' : ∀ x ∈ bs ++ a :: (cs₀ ++ b :: cs₁), ∀ ξ,
            (C.symbol v).symbol ξ * x.weight.symbol.symbol ξ = x.weight.symbol.symbol ξ := he ▸ hC
        have hk₁ : a.kind = .damped := (congrArg SourceCoefficientBudget.kind ha).trans hq
        have hk₂ : b.kind = .damped := (congrArg SourceCoefficientBudget.kind hb).trans hs
        have h := smallMultiplier_budgetedSourceTwoDamped_trace_le Ω hfinite hpos hd hη m hm
          C a b bs cs₀ cs₁ hk₁ hk₂ hCt hC' ht htT hp hτ
        rw [sourceCoefficient_smallTwo_budget, ha, hb, hbs, hcs₀, hcs₁, ← he] at h
        exact smallTrace_bound_enlarge_constant hη.le (relativeHeatMass_nonneg Ω hfinite hpos hd)
          (le_max_left K 0) h
    · let K := sourceCoefficientSmallSingleBudget C T D q before after
      refine ⟨max K 0, le_max_right _ _, ?_⟩
      intro d Ω hfinite hpos hd as has η hη m hm hmc hcnm v t hCt hC hc ht htT hp
      obtain ⟨bs, a, cs, has', hbs, ha, hcs⟩ :=
        budgetedSourceLetters_split as before after q (has.trans hword)
      have hne : bs ++ cs ≠ [] := by
        intro hnil
        have hn' : 2 ≤ (before ++ q :: after).length := hword ▸ hn
        have hlen : before.length = bs.length := by
          rw [← hbs, List.length_map]
        have hlen' : after.length = cs.length := by
          rw [← hcs, List.length_map]
        have hz := congrArg List.length hnil
        simp only [List.length_append, List.length_cons] at hn'
        simp only [List.length_append, List.length_nil] at hz
        omega
      have hk : a.kind = .damped := (congrArg SourceCoefficientBudget.kind ha).trans hq
      have hkind : ∀ x ∈ bs ++ cs, x.kind = .position := by
        intro x hx
        have hxm : x.budget ∈ before ++ after := by
          rw [← hbs, ← hcs, ← List.map_append]
          exact List.mem_map.mpr ⟨x, hx, rfl⟩
        cases hkx : x.kind with
        | position => rfl
        | damped => exact (hsecond ⟨x.budget, hxm, hkx⟩).elim
      have h := smallMultiplier_budgetedSourceSingleDamped_trace_le Ω hfinite hpos hd hη m hm
        D hmc hcnm C a bs cs hne hk hkind hCt (has' ▸ hC) (has' ▸ hc) ht htT hp hτ
      rw [sourceCoefficient_smallSingle_budget, ha, hbs, hcs, ← has'] at h
      exact smallTrace_bound_enlarge_constant hη.le (relativeHeatMass_nonneg Ω hfinite hpos hd)
        (le_max_left K 0) h
  · cases us with
    | nil => simp only [List.length_nil] at hn; omega
    | cons a us =>
      cases us with
      | nil => simp only [List.length_cons, List.length_nil] at hn; omega
      | cons b us =>
        let K := sourceCoefficientSmallProjectionBudget D a (b :: us)
        refine ⟨max K 0, le_max_right _ _, ?_⟩
        intro d Ω hfinite hpos hd as has η hη m hm hmc hcnm v t _ hC hc _ _ _
        obtain ⟨a', tail, has', ha, htail⟩ := List.map_eq_cons_iff.mp has
        obtain ⟨b', tail', htail', hb, htail''⟩ := List.map_eq_cons_iff.mp htail
        have he : as = a' :: b' :: tail' := by rw [has', htail']
        have hk : ∀ x ∈ as, x.kind = .position := by
          intro x hx
          have hxm : x.budget ∈ a :: b :: us := has ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
          cases hkx : x.kind with
          | position => rfl
          | damped => exact (hdamped ⟨x.budget, hxm, hkx⟩).elim
        have h := smallMultiplier_budgetedSourceProjectionTrace_le Ω hfinite hpos hd hη m hm
          D hmc hcnm v C a' b' tail' (he ▸ hC) (he ▸ hc) (he ▸ hk) hτ
        rw [sourceCoefficient_smallProjection_budget, ha, List.map_cons, hb, htail'', ← he] at h
        exact smallTrace_bound_enlarge_constant hη.le (relativeHeatMass_nonneg Ω hfinite hpos hd)
          (le_max_left K 0) h

end HighDimensionalNeumannPolya
