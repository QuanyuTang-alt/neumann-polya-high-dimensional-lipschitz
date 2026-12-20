module

public import HighDimensionalNeumannPolya.SourceRadialMarkedCommonCutoff
public import HighDimensionalNeumannPolya.SmoothMarkedInternalMixedPaths
public import HighDimensionalNeumannPolya.SmoothMarkedProjectionTrace

/-!
Uniform marked relative traces of genuine source words, including every
mixture of position and damped kernels. The original common cutoff,
profiles and descriptor list determine every scalar constant.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def smoothMarkedSourceInternalConstant (T : ℝ) (τ b K : ℝ≥0)
    (us : List CompactRadialProfile) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) : ℝ :=
  smoothMarkedInternalMixedPathConstant T τ b K
    (supportedRadialWordPath (sourceRadialCommonEdges us s.after)) a.weight
    (.projection :: .multiplier (radialEndpointCutoff us) ::
      supportedRadialWordPath (sourceRadialCommonEdges us s.before))
    s.edge.weight (radialEndpointCutoff us)

def smoothMarkedSourceMixedConstant (T : ℝ) (τ b K : ℝ≥0)
    (us : List CompactRadialProfile) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) : ℝ :=
  match a.kind with
  | .damped =>
    smoothMarkedDampedComplementaryPathConstant T τ b K a.weight (radialEndpointCutoff us)
      (supportedRadialWordPath (sourceRadialCommonEdges us as))
  | .position =>
    ((firstWordDescriptors as).map (smoothMarkedSourceInternalConstant T τ b K us a)).sum

def smoothMarkedSourceTraceConstant (T : ℝ) (τ b K : ℝ≥0)
    (us : List CompactRadialProfile) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) : ℝ :=
  smoothMarkedProjectionTraceConstant T b K a as +
    smoothMarkedSourceMixedConstant T τ b K us a as

theorem smoothMarkedSourceInternalConstant_nonneg (T : ℝ) (τ b K : ℝ≥0)
    (us : List CompactRadialProfile) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) :
    0 ≤ smoothMarkedSourceInternalConstant T τ b K us a s :=
  smoothMarkedInternalMixedPathConstant_nonneg _ _ _ _ _ _ _ _ _

theorem smoothMarkedSourceMixedConstant_nonneg (T : ℝ) (τ b K : ℝ≥0)
    (us : List CompactRadialProfile) (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    0 ≤ smoothMarkedSourceMixedConstant T τ b K us a as := by
  unfold smoothMarkedSourceMixedConstant
  cases a.kind with
  | damped => exact smoothMarkedDampedComplementaryPathConstant_nonneg _ _ _ _ _ _ _
  | position =>
    exact List.sum_nonneg (by
      intro x hx
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      exact smoothMarkedSourceInternalConstant_nonneg _ _ _ _ _ _ _)

theorem smoothMarkedSourceTraceConstant_nonneg (T : ℝ) (τ b K : ℝ≥0)
    (us : List CompactRadialProfile) (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    0 ≤ smoothMarkedSourceTraceConstant T τ b K us a as :=
  add_nonneg (smoothMarkedProjectionTraceConstant_nonneg _ _ _ _ _)
    (smoothMarkedSourceMixedConstant_nonneg _ _ _ _ _ _ _)

variable {d : ℕ}

theorem smoothMarkedSourceMixed_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (η b K : ℝ≥0) (hb : ∀ s, |g s| ≤ (η : ℝ) * b)
    (hK : LipschitzWith (η * K) g) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, m.symbol ξ = (g (shellX d 0 ξ) : ℂ))
    (us : List CompactRadialProfile) (a q : SourceRadialLetter) (as : List SourceRadialLetter)
    (hmixed : ∃ x ∈ a :: q :: as, x.kind = .damped) {v t T : ℝ}
    (hs : ∀ x ∈ a :: q :: as, x.weight ∈ us)
    (hu : ∀ u ∈ us, v + u.radius ≤ t) (hC : v + (radialEndpointCutoff us).radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    ‖sourceRadialMarkedRelativeTrace Ω v τ hτ m (a :: q :: as)‖ ≤
      η * smoothMarkedSourceMixedConstant T τ b K us a (q :: as) *
        relativeHeatMass Ω hfinite := by
  classical
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hA := hu _ (hs a List.mem_cons_self)
  have htail : ∀ x ∈ q :: as, x.weight ∈ us :=
    fun x hx => hs x (List.mem_cons_of_mem a hx)
  have hfree : sourceRadialFreeCoefficient Ω (a :: q :: as) = 0 := by
    obtain ⟨x, hx, hk⟩ := hmixed
    exact sourceRadialFreeCoefficient_of_damped_mem Ω _ x hx hk
  unfold sourceRadialMarkedRelativeTrace
  rw [hfree, zero_mul, sub_zero,
    ← sourceRadialCommonEdges_marked_trace_eq Ω hfinite v hτ m us (a :: q :: as)
      (by simp only [List.length_cons]; omega) hs]
  have heHead : supportedRadialWordOperator Ω v τ hτ
      (sourceRadialCommonEdges us (a :: q :: as)) =
        (a.weight.symbol v).operator volume * a.kind.operator Ω τ hτ *
          ((radialEndpointCutoff us).symbol v).operator volume *
            supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us (q :: as)) := rfl
  cases hk : a.kind with
  | damped =>
    have he : m.operator volume * supportedRadialWordOperator Ω v τ hτ
        (sourceRadialCommonEdges us (a :: q :: as)) =
          radialDampedOperator Ω v (a.weight.markedBy g hg v) (radialEndpointCutoff us) τ hτ *
            radialPathOperator Ω v τ hτ
              (supportedRadialWordPath (sourceRadialCommonEdges us (q :: as))) := by
      rw [heHead, supportedRadialWordOperator_eq_path, hk]
      unfold radialDampedOperator
      rw [a.weight.markedBy_operator_eq_mul g hg m hm v]
      simp only [RadialKernelKind.operator, mul_assoc]
    rw [he, smoothMarkedSourceMixedConstant, hk]
    exact (smoothMarkedDamped_complementaryPath_trace_le Ω hfinite hpos hd g hg η b K hb hK
      a.weight (radialEndpointCutoff us)
        (supportedRadialWordPath (sourceRadialCommonEdges us (q :: as))) hA hC
          (supportedRadialWordPath_enclosed _
            (sourceRadialCommonEdges_enclosed us _ htail hu hC)) ht htT hp hτ).2
  | position =>
    obtain ⟨x, hx, hxkind⟩ := hmixed
    have hxtail : x ∈ q :: as := by
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hk] at hxkind; contradiction
      · exact hx
    obtain ⟨s, hmem, he⟩ := firstWordDescriptors_edge (q :: as) x hxtail
    have hword := firstWordDescriptors_spec (q :: as) s hmem
    have hkind : s.edge.kind = .damped := by rw [he]; exact hxkind
    have hbefore : ∀ x ∈ s.before, x.weight ∈ us := by
      intro x hx
      apply htail
      rw [← hword]
      simp only [FirstWordDescriptor.word, List.mem_append, List.mem_cons]
      exact Or.inl hx
    have hafter : ∀ x ∈ s.after, x.weight ∈ us := by
      intro x hx
      apply htail
      rw [← hword]
      simp only [FirstWordDescriptor.word, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr hx)
    have hedge : s.edge.weight ∈ us := by
      apply htail
      rw [← hword]
      simp only [FirstWordDescriptor.word, List.mem_append, List.mem_cons, true_or, or_true]
    let B := supportedRadialWordPath (sourceRadialCommonEdges us s.before)
    let A := supportedRadialWordPath (sourceRadialCommonEdges us s.after)
    let C := radialEndpointCutoff us
    let S := radialDampedOperator Ω v s.edge.weight C τ hτ
    let M := ((a.weight.markedBy g hg v).symbol (d := d) v).operator volume
    let X := M * positionProjection Ω * (C.symbol v).operator volume *
      radialPathOperator Ω v τ hτ B
    have hSclass := (radialDampedOperator_trace_zero Ω hfinite s.edge.weight C
      (hu _ hedge) hC hτ).1
    have heTrace : operatorTrace (m.operator volume *
        supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us (a :: q :: as))) =
          operatorTrace (S * (radialPathOperator Ω v τ hτ A * M *
            radialPathOperator Ω v τ hτ (.projection :: .multiplier C :: B))) := by
      have hc := operatorTrace_cyclic (hSclass.comp_right (radialPathOperator Ω v τ hτ A)) X
      rw [heHead, ← hword, sourceRadialCommonEdges_firstWord_operator_eq Ω v hτ us s hkind,
        supportedRadialWordOperator_eq_path, supportedRadialWordOperator_eq_path, hk]
      simp only [← mul_assoc]
      rw [← a.weight.markedBy_operator_eq_mul g hg m hm v]
      simpa only [← ContinuousLinearMap.mul_def, X, S, M, A, B, C, radialPathOperator,
        List.map_cons, List.prod_cons, RadialPathFactor.operator, RadialKernelKind.operator,
        mul_assoc] using hc
    rw [heTrace, smoothMarkedSourceMixedConstant, hk]
    have hBpath := supportedRadialWordPath_enclosed _
      (sourceRadialCommonEdges_enclosed us _ hbefore hu hC)
    have hApath := supportedRadialWordPath_enclosed _
      (sourceRadialCommonEdges_enclosed us _ hafter hu hC)
    have hboundary : ∀ y ∈ .projection :: .multiplier C :: B, y.Enclosed v t := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · trivial
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hC
        · exact hBpath y hy
    have h := (smoothMarkedInternal_mixedPath_trace_le Ω hfinite hpos hd g hg η b K hb hK m hm
      A a.weight (.projection :: .multiplier C :: B) s.edge.weight C (hu _ hedge) hC hA
        hApath hboundary ht htT hp hτ).2
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hB
    apply mul_le_mul_of_nonneg_left _ η.coe_nonneg
    exact List.single_le_sum (by
      intro y hy
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
      exact smoothMarkedSourceInternalConstant_nonneg _ _ _ _ _ _ _)
        _ (List.mem_map.mpr ⟨s, hmem, rfl⟩)

theorem smoothMarkedSourceTrace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (η b K : ℝ≥0) (hb : ∀ s, |g s| ≤ (η : ℝ) * b)
    (hK : LipschitzWith (η * K) g) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, m.symbol ξ = (g (shellX d 0 ξ) : ℂ))
    (us : List CompactRadialProfile) (a q : SourceRadialLetter) (as : List SourceRadialLetter)
    {v t T : ℝ} (hs : ∀ x ∈ a :: q :: as, x.weight ∈ us)
    (hu : ∀ u ∈ us, v + u.radius ≤ t) (hC : v + (radialEndpointCutoff us).radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    ‖sourceRadialMarkedRelativeTrace Ω v τ hτ m (a :: q :: as)‖ ≤
      η * smoothMarkedSourceTraceConstant T τ b K us a (q :: as) *
        relativeHeatMass Ω hfinite := by
  classical
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  unfold smoothMarkedSourceTraceConstant
  by_cases hmixed : ∃ x ∈ a :: q :: as, x.kind = .damped
  · apply (smoothMarkedSourceMixed_trace_le Ω hfinite hpos hd g hg η b K hb hK m hm
      us a q as hmixed hs hu hC ht htT hp hτ).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (smoothMarkedProjectionTraceConstant_nonneg T b K a (q :: as)))
        η.coe_nonneg) hB
  · have hkind : ∀ x ∈ a :: q :: as, x.kind = .position := by
      intro x hx
      cases hk : x.kind with
      | position => rfl
      | damped => exact (hmixed ⟨x, hx, hk⟩).elim
    apply (smoothMarkedSourceProjectionTrace_le Ω hfinite hpos hd g hg η b K hb hK m hm
      a q as hkind (fun x hx => hu _ (hs x hx)) ht htT hp hτ).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (smoothMarkedSourceMixedConstant_nonneg T τ b K us a (q :: as)))
        η.coe_nonneg) hB

end HighDimensionalNeumannPolya
