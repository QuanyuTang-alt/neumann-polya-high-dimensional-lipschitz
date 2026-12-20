module

public import HighDimensionalNeumannPolya.SourceRadialCommonCutoff
public import HighDimensionalNeumannPolya.SourceRadialEndpointTraceClass
public import HighDimensionalNeumannPolya.FreeRadialCoordinateIdentity

/-!
Relative trace bounds for literal radial source words. The projection
channel uses the genuine free product; a damped channel has free
coefficient zero and is estimated in its original cyclic position.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem sourceRadialWord_isTraceClass_of_length (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (as : List SourceRadialLetter) (hn : 2 ≤ as.length) :
    IsTraceClass (sourceRadialWordOperator Ω v τ hτ as) := by
  cases as with
  | nil => simp only [List.length_nil] at hn; omega
  | cons a as =>
    cases as with
    | nil => simp only [List.length_cons, List.length_nil] at hn; omega
    | cons b as => exact sourceRadialWord_isTraceClass_unrestricted Ω hfinite v hτ a b as

theorem sourceRadialCommonEdges_trace_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (us : List CompactRadialProfile) (as : List SourceRadialLetter) (hn : 2 ≤ as.length)
    (hs : ∀ a ∈ as, a.weight ∈ us) :
    operatorTrace (supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us as)) =
      operatorTrace (sourceRadialWordOperator Ω v τ hτ as) := by
  have hne : as ≠ [] := by intro h; subst as; simp at hn
  have hclass := sourceRadialWord_isTraceClass_of_length Ω hfinite v hτ as hn
  rw [sourceRadialCommonEdges_operator Ω v hτ us as hne hs]
  have hc := operatorTrace_cyclic hclass (((radialEndpointCutoff us).symbol v).operator volume)
  have he : ((radialEndpointCutoff us).symbol v).operator volume *
      sourceRadialWordOperator Ω v τ hτ as = sourceRadialWordOperator Ω v τ hτ as := by
    unfold sourceRadialWordOperator SourceRadialLetter.operator
    apply endpoint_mul_word _ _ _ as hne
    intro a ha
    exact radialEndpointCutoff_operator_mul us a.weight (hs a ha) v
  change operatorTrace (((radialEndpointCutoff us).symbol v).operator volume *
    sourceRadialWordOperator Ω v τ hτ as) =
      operatorTrace (sourceRadialWordOperator Ω v τ hτ as *
        ((radialEndpointCutoff us).symbol v).operator volume) at hc
  rw [he] at hc
  exact hc.symm

theorem sourceRadialProjectionWord_eq (Ω : Opens (Point d)) (v T : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (as : List SourceRadialLetter)
    (hs : ∀ a ∈ as, a.kind = .position) :
    projectionWord (positionProjection Ω) ((sourceRadialProfiles as).map (fun u => u.letter T v)) =
      positionProjection Ω * sourceRadialWordOperator Ω v τ hτ as := by
  induction as with
  | nil => simp only [sourceRadialProfiles, List.map_nil, projectionWord,
      sourceRadialWordOperator, List.prod_nil, mul_one]
  | cons a as ih =>
    have ht := ih (fun b hb => hs b (List.mem_cons_of_mem a hb))
    have ha := hs a List.mem_cons_self
    simp only [sourceRadialProfiles, List.map_cons, projectionWord,
      sourceRadialWordOperator, List.prod_cons, SourceRadialLetter.operator, ha,
      RadialKernelKind.operator] at ht ⊢
    rw [ht]
    simp only [CompactRadialProfile.letter, symbolProjectionLetter, mul_assoc]

theorem sourceRadialProjectionWord_right (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (as : List SourceRadialLetter) (hne : as ≠ [])
    (hs : ∀ a ∈ as, a.kind = .position) :
    sourceRadialWordOperator Ω v τ hτ as * positionProjection Ω =
      sourceRadialWordOperator Ω v τ hτ as := by
  induction as with
  | nil => exact (hne rfl).elim
  | cons a as ih =>
    have ha := hs a List.mem_cons_self
    cases as with
    | nil =>
      simp only [sourceRadialWordOperator, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, SourceRadialLetter.operator, ha, RadialKernelKind.operator,
        mul_assoc, positionProjection_idempotent]
    | cons b bs =>
      have ht := ih (List.cons_ne_nil _ _) (fun q hq => hs q (List.mem_cons_of_mem a hq))
      change a.operator Ω v τ hτ * sourceRadialWordOperator Ω v τ hτ (b :: bs) *
        positionProjection Ω = a.operator Ω v τ hτ * sourceRadialWordOperator Ω v τ hτ (b :: bs)
      rw [mul_assoc, ht]

theorem sourceRadialFreeCoefficient_all_position (Ω : Opens (Point d))
    (as : List SourceRadialLetter) (hs : ∀ a ∈ as, a.kind = .position) :
    sourceRadialFreeCoefficient Ω as = (domainVolume (Ω : Set (Point d)) : ℂ) := by
  have hp : (as.map (fun a => a.kind.freeScalar)).prod = (1 : ℂ) := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      have ha := hs a List.mem_cons_self
      have ht := ih (fun b hb => hs b (List.mem_cons_of_mem a hb))
      rw [List.map_cons, List.prod_cons, ha, ht]
      exact one_mul (1 : ℂ)
  rw [sourceRadialFreeCoefficient, hp, mul_one]

theorem uniform_sourceRadialProjectionTrace {T : ℝ} (hT : 0 ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ,
          ∀ a b : SourceRadialLetter, ∀ as : List SourceRadialLetter,
            (∀ q ∈ a :: b :: as, q.kind = .position) →
              (∀ q ∈ a :: b :: as, v + q.weight.radius ≤ t) →
                ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                  ‖sourceRadialRelativeTrace Ω v τ hτ a b as‖ ≤
                    radialTraceBudget T (sourceRadialProfiles (a :: b :: as)) *
                      relativeHeatMass Ω hfinite := by
  obtain ⟨d₀, hd₀⟩ := uniform_radialProjectionWords hT
  refine ⟨d₀, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v a b as hkind hs τ hτ
  have hprofiles : ∀ u ∈ sourceRadialProfiles (a :: b :: as), v + u.radius ≤ t := by
    intro u hu
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    exact hs q hq
  have hne : sourceRadialProfiles (a :: b :: as) ≠ [] := by
    simp [sourceRadialProfiles]
  have h := (hd₀ d hd Ω hfinite hpos t ht htT v
    (sourceRadialProfiles (a :: b :: as)) hne hprofiles).2.1
  rw [sourceRadialProjectionWord_eq Ω v T hτ _ hkind] at h
  have hc := operatorTrace_cyclic
    (sourceRadialWord_isTraceClass_unrestricted Ω hfinite v hτ a b as) (positionProjection Ω)
  change operatorTrace (positionProjection Ω * sourceRadialWordOperator Ω v τ hτ (a :: b :: as)) =
    operatorTrace (sourceRadialWordOperator Ω v τ hτ (a :: b :: as) * positionProjection Ω) at hc
  rw [sourceRadialProjectionWord_right Ω v hτ _ (List.cons_ne_nil _ _) hkind] at hc
  rw [hc] at h
  unfold sourceRadialRelativeTrace sourceRadialFreeTrace
  rw [sourceRadialFreeCoefficient_all_position Ω _ hkind]
  simpa only [sourceRadialProfiles, List.map_map, Function.comp_def, scalarRadialWord] using h

def sourceRadialDampedTraceConstant (T : ℝ) (τ : ℝ≥0) (us : List CompactRadialProfile)
    (s : FirstWordDescriptor SourceRadialLetter) : ℝ :=
  radialComplementaryPathConstant .damped T τ s.edge.weight (radialEndpointCutoff us)
    (supportedRadialWordPath (sourceRadialCommonEdges us s.after) ++
      supportedRadialWordPath (sourceRadialCommonEdges us s.before))

theorem sourceRadialFreeCoefficient_damped (Ω : Opens (Point d))
    (s : FirstWordDescriptor SourceRadialLetter) (hs : s.edge.kind = .damped) :
    sourceRadialFreeCoefficient Ω s.word = 0 := by
  simp only [sourceRadialFreeCoefficient, FirstWordDescriptor.word, List.map_append,
    List.prod_append, List.map_cons, List.prod_cons, hs, RadialKernelKind.freeScalar,
    zero_mul, mul_zero]

theorem sourceRadialDampedWord_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (us : List CompactRadialProfile) (s : FirstWordDescriptor SourceRadialLetter)
    (hn : 2 ≤ s.word.length) (hkind : s.edge.kind = .damped) {v t T : ℝ}
    (hs : ∀ q ∈ s.word, q.weight ∈ us)
    (hu : ∀ u ∈ us, v + u.radius ≤ t)
    (hC : v + (radialEndpointCutoff us).radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    ‖operatorTrace (sourceRadialWordOperator Ω v τ hτ s.word)‖ ≤
      sourceRadialDampedTraceConstant T τ us s * relativeHeatMass Ω hfinite := by
  have hbefore : ∀ q ∈ s.before, q.weight ∈ us := by
    intro q hq
    exact hs q (by simp [FirstWordDescriptor.word, hq])
  have hafter : ∀ q ∈ s.after, q.weight ∈ us := by
    intro q hq
    exact hs q (by simp [FirstWordDescriptor.word, hq])
  have hedge : s.edge.weight ∈ us := hs s.edge (by simp [FirstWordDescriptor.word])
  have hb := supportedRadialWordPath_enclosed _
    (sourceRadialCommonEdges_enclosed us _ hbefore hu hC)
  have ha := supportedRadialWordPath_enclosed _
    (sourceRadialCommonEdges_enclosed us _ hafter hu hC)
  have h := (radialDisplacement_cyclicPath_trace_le .damped Ω hfinite hpos hd
    s.edge.weight (radialEndpointCutoff us)
    (supportedRadialWordPath (sourceRadialCommonEdges us s.before))
    (supportedRadialWordPath (sourceRadialCommonEdges us s.after))
    (hu _ hedge) hC hb ha ht htT hp hτ).2
  have he : supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us s.word) =
      supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us s.before) *
        radialDampedOperator Ω v s.edge.weight (radialEndpointCutoff us) τ hτ *
          supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us s.after) := by
    simp only [supportedRadialWordOperator, sourceRadialCommonEdges, FirstWordDescriptor.word,
      List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      SourceRadialLetter.supported, SupportedRadialEdge.operator, hkind,
      RadialKernelKind.operator, radialDampedOperator, mul_assoc]
  rw [← sourceRadialCommonEdges_trace_eq Ω hfinite v hτ us s.word hn hs, he,
    supportedRadialWordOperator_eq_path, supportedRadialWordOperator_eq_path]
  exact h

theorem sourceRadialDampedTraceConstant_nonneg (T : ℝ) (τ : ℝ≥0)
    (us : List CompactRadialProfile) (s : FirstWordDescriptor SourceRadialLetter) :
    0 ≤ sourceRadialDampedTraceConstant T τ us s :=
  radialComplementaryPathConstant_nonneg .damped _ _ _ _ _

def sourceRadialRelativeTraceBudget (T : ℝ) (τ : ℝ≥0) (us : List CompactRadialProfile)
    (as : List SourceRadialLetter) : ℝ :=
  radialTraceBudget T (sourceRadialProfiles as) +
    ((firstWordDescriptors as).map (sourceRadialDampedTraceConstant T τ us)).sum

theorem uniform_sourceRadialRelativeTrace {T : ℝ} (hT : 0 ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ,
          ∀ us : List CompactRadialProfile, ∀ a b : SourceRadialLetter,
            ∀ as : List SourceRadialLetter, (∀ q ∈ a :: b :: as, q.weight ∈ us) →
              (∀ u ∈ us, v + u.radius ≤ t) → v + (radialEndpointCutoff us).radius ≤ t →
                ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                  ‖sourceRadialRelativeTrace Ω v τ hτ a b as‖ ≤
                    sourceRadialRelativeTraceBudget T τ us (a :: b :: as) *
                      relativeHeatMass Ω hfinite := by
  classical
  obtain ⟨DP, hDP⟩ := uniform_sourceRadialProjectionTrace hT
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max DP (max D 4), ?_⟩
  intro d hd Ω hfinite hpos t ht htT v us a b as hs hu hC τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans ((le_max_right DP (max D 4)).trans hd)
  have hDd : (D : ℝ) ≤ d := by
    exact_mod_cast (le_max_left D 4).trans ((le_max_right DP (max D 4)).trans hd)
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have hsum : 0 ≤ ((firstWordDescriptors (a :: b :: as)).map
      (sourceRadialDampedTraceConstant T τ us)).sum :=
    List.sum_nonneg (by
      intro x hx
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      exact sourceRadialDampedTraceConstant_nonneg T τ us s)
  have hpure : 0 ≤ radialTraceBudget T (sourceRadialProfiles (a :: b :: as)) := by
    rw [← (radialProjectionWord_budgets (d := 0) T 0
      (sourceRadialProfiles (a :: b :: as))).2.2]
    exact projectionTraceBudget_nonneg _
  by_cases hm : ∃ q ∈ a :: b :: as, q.kind = .damped
  · obtain ⟨q, hq, hqkind⟩ := hm
    obtain ⟨s, hmem, he⟩ := firstWordDescriptors_edge (a :: b :: as) q hq
    have hword := firstWordDescriptors_spec (a :: b :: as) s hmem
    have hkind : s.edge.kind = .damped := by rw [he]; exact hqkind
    have hn : 2 ≤ s.word.length := by rw [hword]; simp only [List.length_cons]; omega
    have h := sourceRadialDampedWord_trace_le Ω hfinite hpos hd4 us s hn hkind
      (by rw [hword]; exact hs) hu hC ht htT hp hτ
    have hfree : sourceRadialFreeTrace Ω v a (b :: as) = 0 := by
      unfold sourceRadialFreeTrace
      rw [← hword, sourceRadialFreeCoefficient_damped Ω s hkind, zero_mul]
    unfold sourceRadialRelativeTrace
    rw [hfree, sub_zero]
    rw [hword] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hB
    have hc : sourceRadialDampedTraceConstant T τ us s ≤
        ((firstWordDescriptors (a :: b :: as)).map (sourceRadialDampedTraceConstant T τ us)).sum :=
      List.single_le_sum (by
        intro x hx
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
        exact sourceRadialDampedTraceConstant_nonneg T τ us s)
        _ (List.mem_map.mpr ⟨s, hmem, rfl⟩)
    exact hc.trans (le_add_of_nonneg_left hpure)
  · have hkind : ∀ q ∈ a :: b :: as, q.kind = .position := by
      intro q hq
      cases hk : q.kind with
      | position => rfl
      | damped => exact (hm ⟨q, hq, hk⟩).elim
    have h := hDP d ((le_max_left DP (max D 4)).trans hd) Ω hfinite hpos t ht htT v
      a b as hkind (fun q hq => hu _ (hs q hq)) τ hτ
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum) hB)

end HighDimensionalNeumannPolya
