module

public import HighDimensionalNeumannPolya.SourceRadialEndpointTraceClass
public import HighDimensionalNeumannPolya.SourceRadialCommonCutoff
public import HighDimensionalNeumannPolya.FiniteRadialDisplacementTrace

/-!
Actual source endpoint displacement traces are bounded by the finite
supported-subword estimate using one common cutoff. The differentiated
endpoint and all surrounding original weights are retained.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceRadialDisplacementConstant (T : ℝ) (τ : ℝ≥0)
    (us : List CompactRadialProfile) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) : ℝ :=
  finiteRadialSubwordDisplacementConstant T τ []
    (sourceRadialCommonEdges us (a :: s.before))
    (sourceRadialCommonEdges us (s.edge.derivative :: s.after))

theorem sourceRadialEndpointDisplacement_commonCutoff (Ω : Opens (Point d))
    (v t : ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (us : List CompactRadialProfile)
    (a : SourceRadialLetter) (s : FirstWordDescriptor SourceRadialLetter)
    (hpre : ∀ q ∈ a :: s.before, q.weight ∈ us)
    (hpost : ∀ q ∈ s.edge.derivative :: s.after, q.weight ∈ us) :
    momentumDoubleCommutator (supportedMomentumShellTime (d := d) 0 t)
        (supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us (a :: s.before))) *
      supportedRadialWordOperator Ω v τ hτ
        (sourceRadialCommonEdges us (s.edge.derivative :: s.after)) =
      sourceRadialEndpointDisplacement Ω v t τ hτ a s *
        ((radialEndpointCutoff us).symbol v).operator volume := by
  rw [sourceRadialCommonEdges_operator Ω v hτ us _ (List.cons_ne_nil _ _) hpre,
    sourceRadialCommonEdges_operator Ω v hτ us _ (List.cons_ne_nil _ _) hpost]
  have hw := radialEndpointCutoff_operator_mul (d := d) us s.edge.weight.derivative
    (hpost s.edge.derivative List.mem_cons_self) v
  have hpw : sourceRadialWordOperator Ω v τ hτ (a :: s.before) =
      (a.weight.symbol v).operator volume * sourceRadialEndpointMiddle Ω v τ hτ a s := by
    simp only [sourceRadialWordOperator, List.map_cons, List.prod_cons,
      SourceRadialLetter.operator, sourceRadialEndpointMiddle, mul_assoc]
  have hqw : sourceRadialWordOperator Ω v τ hτ (s.edge.derivative :: s.after) =
      (s.edge.weight.derivative.symbol v).operator volume *
        sourceRadialEndpointTail Ω v τ hτ s := by
    simp only [sourceRadialWordOperator, List.map_cons, List.prod_cons,
      SourceRadialLetter.operator, SourceRadialLetter.derivative,
      sourceRadialEndpointTail, mul_assoc]
  rw [hpw, hqw, ← momentumDoubleCommutator_sandwich]
  unfold sourceRadialEndpointDisplacement radialEndpointDisplacementOperator
  simp only [mul_assoc]
  rw [← mul_assoc (((radialEndpointCutoff us).symbol v).operator volume)
    (((s.edge.weight.derivative).symbol v).operator volume)
    (sourceRadialEndpointTail Ω v τ hτ s *
      ((radialEndpointCutoff us).symbol v).operator volume), hw]

theorem sourceRadialEndpointDisplacement_cutoff_left (Ω : Opens (Point d))
    (v t : ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (us : List CompactRadialProfile)
    (a : SourceRadialLetter) (s : FirstWordDescriptor SourceRadialLetter)
    (ha : a.weight ∈ us) :
    ((radialEndpointCutoff us).symbol v).operator volume *
      sourceRadialEndpointDisplacement Ω v t τ hτ a s =
        sourceRadialEndpointDisplacement Ω v t τ hτ a s := by
  unfold sourceRadialEndpointDisplacement radialEndpointDisplacementOperator
  simp only [← mul_assoc]
  rw [radialEndpointCutoff_operator_mul us a.weight ha v]

theorem sourceRadialEndpointDisplacement_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (us : List CompactRadialProfile) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) {v t T : ℝ}
    (hpre : ∀ q ∈ a :: s.before, q.weight ∈ us)
    (hpost : ∀ q ∈ s.edge.derivative :: s.after, q.weight ∈ us)
    (hu : ∀ u ∈ us, v + u.radius ≤ t)
    (hC : v + (radialEndpointCutoff us).radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (sourceRadialEndpointDisplacement Ω v t τ hτ a s) ∧
      ‖operatorTrace (sourceRadialEndpointDisplacement Ω v t τ hτ a s)‖ ≤
        sourceRadialDisplacementConstant T τ us a s * relativeHeatMass Ω hfinite := by
  have ha : v + a.weight.radius ≤ t := hu _ (hpre a List.mem_cons_self)
  have hw : v + s.edge.weight.derivative.radius ≤ t :=
    hu _ (hpost s.edge.derivative List.mem_cons_self)
  have hclass := sourceRadialEndpointDisplacement_isTraceClass Ω hfinite hτ a s ha hw
  have hen : ∀ q ∈ [] ++ sourceRadialCommonEdges us (a :: s.before) ++
      sourceRadialCommonEdges us (s.edge.derivative :: s.after), q.Enclosed v t := by
    intro q hq
    simp only [List.nil_append, List.mem_append] at hq
    rcases hq with hq | hq
    · exact sourceRadialCommonEdges_enclosed us _ hpre hu hC q hq
    · exact sourceRadialCommonEdges_enclosed us _ hpost hu hC q hq
  have h := (finiteRadialSubwordDisplacement_trace_le Ω hfinite hpos hd []
    (sourceRadialCommonEdges us (a :: s.before))
    (sourceRadialCommonEdges us (s.edge.derivative :: s.after)) hen ht htT hp hτ).2.2
  change ‖operatorTrace ((1 : FreeL2 d →L[ℂ] FreeL2 d) * _ * _)‖ ≤ _ at h
  rw [one_mul, sourceRadialEndpointDisplacement_commonCutoff Ω v t hτ us a s hpre hpost] at h
  have hc := operatorTrace_cyclic hclass (((radialEndpointCutoff us).symbol v).operator volume)
  change operatorTrace (((radialEndpointCutoff us).symbol v).operator volume *
    sourceRadialEndpointDisplacement Ω v t τ hτ a s) =
      operatorTrace (sourceRadialEndpointDisplacement Ω v t τ hτ a s *
        ((radialEndpointCutoff us).symbol v).operator volume) at hc
  rw [sourceRadialEndpointDisplacement_cutoff_left Ω v t hτ us a s
    (hpre a List.mem_cons_self)] at hc
  rw [← hc] at h
  exact ⟨hclass, h⟩

def sourceRadialDisplacementSum (Ω : Opens (Point d)) (v t : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) : FreeL2 d →L[ℂ] FreeL2 d :=
  ((firstWordDescriptors as).map (sourceRadialEndpointDisplacement Ω v t τ hτ a)).sum

def sourceRadialDisplacementSumConstant (T : ℝ) (τ : ℝ≥0)
    (us : List CompactRadialProfile) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) : ℝ :=
  ((firstWordDescriptors as).map (sourceRadialDisplacementConstant T τ us a)).sum

theorem sourceRadialDisplacementSum_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (us : List CompactRadialProfile) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) {v t T : ℝ}
    (ha : a.weight ∈ us) (hs : ∀ b ∈ as, b.weight ∈ us ∧ b.weight.derivative ∈ us)
    (hu : ∀ u ∈ us, v + u.radius ≤ t)
    (hC : v + (radialEndpointCutoff us).radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (sourceRadialDisplacementSum Ω v t τ hτ a as) ∧
      ((firstWordDescriptors as).map (fun s =>
        ‖operatorTrace (sourceRadialEndpointDisplacement Ω v t τ hτ a s)‖)).sum ≤
          sourceRadialDisplacementSumConstant T τ us a as * relativeHeatMass Ω hfinite ∧
      ‖operatorTrace (sourceRadialDisplacementSum Ω v t τ hτ a as)‖ ≤
        sourceRadialDisplacementSumConstant T τ us a as * relativeHeatMass Ω hfinite := by
  apply list_trace_bound (firstWordDescriptors as)
    (sourceRadialEndpointDisplacement Ω v t τ hτ a)
    (sourceRadialDisplacementConstant T τ us a) (relativeHeatMass Ω hfinite)
  intro s hmem
  have he := firstWordDescriptors_spec as s hmem
  have hbefore (q : SourceRadialLetter) (hq : q ∈ s.before) : q ∈ as := by
    rw [← he]
    simp [FirstWordDescriptor.word, hq]
  have hedge : s.edge ∈ as := by rw [← he]; simp [FirstWordDescriptor.word]
  have hafter (q : SourceRadialLetter) (hq : q ∈ s.after) : q ∈ as := by
    rw [← he]
    simp [FirstWordDescriptor.word, hq]
  apply sourceRadialEndpointDisplacement_trace_le Ω hfinite hpos hd us a s _ _ hu hC ht htT hp hτ
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ha
    · exact (hs q (hbefore q hq)).1
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (hs s.edge hedge).2
    · exact (hs q (hafter q hq)).1

theorem uniform_sourceRadialDisplacementSum {T : ℝ} :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ,
          ∀ us : List CompactRadialProfile, ∀ a : SourceRadialLetter,
            ∀ as : List SourceRadialLetter,
              a.weight ∈ us → (∀ b ∈ as, b.weight ∈ us ∧ b.weight.derivative ∈ us) →
                (∀ u ∈ us, v + u.radius ≤ t) →
                  v + (radialEndpointCutoff us).radius ≤ t →
                    ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                      ‖operatorTrace (sourceRadialDisplacementSum Ω v t τ hτ a as)‖ ≤
                        sourceRadialDisplacementSumConstant T τ us a as *
                          relativeHeatMass Ω hfinite := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v us a as ha hs hu hC τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  exact (sourceRadialDisplacementSum_trace_le Ω hfinite hpos hd4 us a as
    ha hs hu hC ht htT hp hτ).2.2

end HighDimensionalNeumannPolya
