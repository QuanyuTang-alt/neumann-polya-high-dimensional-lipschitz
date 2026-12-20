module

public import HighDimensionalNeumannPolya.SmoothMarkedRadialControls

/-!
Actual marked relative traces of pure-position source words. The
original radial profiles determine the support and every constant.
The small factor is retained outside the complete trace budget.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def smoothMarkedProjectionTraceConstant (T : ℝ) (b K : ℝ≥0)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) : ℝ :=
  (a.weight.markedValueControl b : ℝ) * radialTraceBudget T (sourceRadialProfiles as) +
    (a.weight.markedCommutatorControl b K T : ℝ) *
      radialCommutatorBudget T (sourceRadialProfiles as)

theorem smoothMarkedProjectionTraceConstant_nonneg (T : ℝ) (b K : ℝ≥0)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    0 ≤ smoothMarkedProjectionTraceConstant T b K a as := by
  have he := radialProjectionWord_budgets (d := 0) T 0 (sourceRadialProfiles as)
  unfold smoothMarkedProjectionTraceConstant
  rw [← he.2.2, ← he.2.1]
  exact add_nonneg (mul_nonneg (a.weight.markedValueControl b).coe_nonneg
    (projectionTraceBudget_nonneg _))
      (mul_nonneg (a.weight.markedCommutatorControl b K T).coe_nonneg
        (projectionCommutatorBudget_nonneg _))

variable {d : ℕ}

theorem smoothMarkedSourceProjectionTrace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (η b K : ℝ≥0) (hb : ∀ s, |g s| ≤ (η : ℝ) * b)
    (hK : LipschitzWith (η * K) g) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, m.symbol ξ = (g (shellX d 0 ξ) : ℂ))
    (a q : SourceRadialLetter) (as : List SourceRadialLetter)
    (hkind : ∀ u ∈ a :: q :: as, u.kind = .position)
    {v t T : ℝ} (hu : ∀ u ∈ a :: q :: as, v + u.weight.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    ‖sourceRadialMarkedRelativeTrace Ω v τ hτ m (a :: q :: as)‖ ≤
      η * smoothMarkedProjectionTraceConstant T b K a (q :: as) *
        relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let s := a.weight.explicitlyMarkedSymbol (d := d) g hg η b hb v
  let l := a.weight.explicitlyMarkedLetter (d := d) g hg η b K hb T v
  let ps := sourceRadialProfiles (q :: as)
  let ls := ps.map (fun u => u.letter (d := d) T v)
  let ss := ps.map (fun u => u.symbol (d := d) v)
  have htailKind : ∀ u ∈ q :: as, u.kind = .position :=
    fun u h => hkind u (List.mem_cons_of_mem a h)
  have htailSupport : ∀ u ∈ ps, v + u.radius ≤ t := by
    intro u h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    exact hu z (List.mem_cons_of_mem a hz)
  have hl : ProjectionLetterControlled P (relativeHeatMass Ω hfinite) l :=
    a.weight.explicitlyMarkedLetter_controlled Ω hfinite hpos hd g hg η b K hb hK
      (hu a List.mem_cons_self) ht htT hp
  have hls : ∀ u ∈ ls, ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    exact z.letter_controlled Ω hfinite hpos hd (htailSupport z hz) ht htT hp
  have hsupport : ∀ u ∈ s :: ss, ∀ ξ : Point d,
      (frozenFrequencyRadius 0 ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ → u.symbol ξ = 0 := by
    intro u h ξ hξ
    have hx : shellX d t ξ < 0 := by
      rw [← frozenXSymbol_zero_eq_shellX]
      exact frozenXSymbol_neg_outside 0 ((d : ℝ) / 2) t ξ hξ
    rcases List.mem_cons.mp h with rfl | h
    · exact radialWeightSymbol_supported _ _ _
        (a.weight.markedBy_zero_below g hg v) (hu a List.mem_cons_self) ξ hx
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
      exact z.symbol_supported (htailSupport z hz) ξ hx
  have hfree := boundedSymbolProduct_position_trace Ω hfinite
    (frozenFrequencyRadius 0 ((d : ℝ) / 2) t) (s :: ss)
      (List.cons_ne_nil _ _) hsupport
  have heFree : projectionFreeProduct (l :: ls) =
      (boundedSymbolProduct (s :: ss)).operator volume := by
    change s.operator volume * projectionFreeProduct ls = _
    rw [radialProjectionWord_freeProduct]
    exact (boundedSymbolMul_operator volume _ _).symm
  have h := projectionWord_relativeTrace P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd) (l :: ls)
      (fun u h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact hl
        · exact hls u h)
      (by rw [heFree]; exact hfree.1)
  have heMark : s.operator volume = m.operator volume * (a.weight.symbol v).operator volume := by
    rw [← boundedSymbolMul_operator]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    change (a.weight.explicitlyMarkedSymbol g hg η b hb v).symbol ξ =
      m.symbol ξ * (a.weight.symbol v).symbol ξ
    rw [a.weight.explicitlyMarkedSymbol_eq g hg η b hb v ξ, hm ξ]
  have heWord : projectionWord P (l :: ls) =
      P * (m.operator volume * sourceRadialWordOperator Ω v τ hτ (a :: q :: as)) := by
    change P * s.operator volume * projectionWord P ls = _
    rw [heMark, sourceRadialProjectionWord_eq Ω v T hτ (q :: as) htailKind]
    simp only [sourceRadialWordOperator, List.map_cons, List.prod_cons,
      SourceRadialLetter.operator, hkind a List.mem_cons_self, RadialKernelKind.operator,
      mul_assoc, P]
  have hclass := (sourceRadialWord_isTraceClass_unrestricted Ω hfinite v hτ a q as).comp_left
    (m.operator volume)
  have heTrace : operatorTrace (projectionWord P (l :: ls)) =
      operatorTrace (m.operator volume * sourceRadialWordOperator Ω v τ hτ (a :: q :: as)) := by
    rw [heWord]
    have hc := operatorTrace_cyclic hclass P
    change operatorTrace (P * (m.operator volume * sourceRadialWordOperator Ω v τ hτ _)) =
      operatorTrace ((m.operator volume * sourceRadialWordOperator Ω v τ hτ _) * P) at hc
    rw [mul_assoc, sourceRadialProjectionWord_right Ω v hτ _ (List.cons_ne_nil _ _) hkind] at hc
    exact hc
  have heScalar (ξ : Point d) : ((s :: ss).map (fun u => u.symbol ξ)).prod =
      m.symbol ξ * scalarRadialWord v (a :: q :: as) ξ := by
    simp only [List.map_cons, List.prod_cons, ss, ps, sourceRadialProfiles, List.map_map,
      Function.comp_def, scalarRadialWord]
    rw [a.weight.explicitlyMarkedSymbol_eq g hg η b hb v ξ, ← hm ξ]
    ring
  have heBudget : projectionTraceBudget (l :: ls) =
      η * smoothMarkedProjectionTraceConstant T b K a (q :: as) := by
    have he := radialProjectionWord_budgets (d := d) T v ps
    change (η * a.weight.markedValueControl b : ℝ≥0) *
        projectionTraceBudget ls +
      (η * a.weight.markedCommutatorControl b K T : ℝ≥0) *
        projectionCommutatorBudget ls = _
    rw [he.2.2, he.2.1]
    simp only [NNReal.coe_mul, smoothMarkedProjectionTraceConstant, ps]
    ring
  rw [heTrace, heFree, hfree.2, heBudget] at h
  simp_rw [heScalar] at h
  unfold sourceRadialMarkedRelativeTrace
  rw [sourceRadialFreeCoefficient_all_position Ω _ hkind]
  exact h.2

end HighDimensionalNeumannPolya
