module

public import HighDimensionalNeumannPolya.SourceRadialMarkedLinear

/-!
Uniform continuity in the multiplier of an actual marked source trace.
The continuity constant is finite for each fixed word and domain. It is
used only to pass to smooth limits, not as a dimension-uniform estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem boundedSymbol_operator_sub_norm_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (m n : BoundedSymbol α) (δ : ℝ≥0)
    (hδ : ∀ x, ‖m.symbol x - n.symbol x‖ ≤ δ) :
    ‖m.operator μ - n.operator μ‖ ≤ δ := by
  let q : BoundedSymbol α :=
    ⟨fun x => m.symbol x - n.symbol x, m.measurable.sub n.measurable, δ, hδ⟩
  have he : q.operator μ = m.operator μ - n.operator μ := by
    rw [← boundedSymbolSub_operator]
    exact BoundedSymbol.operator_eq_of_symbol_eq _ μ _ (fun _ => rfl)
  rw [← he]
  exact q.norm_operator_le μ

def sourceRadialMarkContinuityConstant (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (as : List SourceRadialLetter) : ℝ :=
  traceNorm (sourceRadialWordOperator Ω v τ hτ as) +
    ‖sourceRadialFreeCoefficient Ω as‖ * ∫ ξ : Point d, ‖scalarRadialWord v as ξ‖

theorem sourceRadialMarkContinuityConstant_nonneg (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (as : List SourceRadialLetter) :
    0 ≤ sourceRadialMarkContinuityConstant Ω v τ hτ as :=
  add_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (norm_nonneg _) (integral_nonneg (fun _ => norm_nonneg _)))

theorem sourceRadialMarkedRelativeTrace_sub_norm_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (m n : BoundedSymbol (Point d))
    (as : List SourceRadialLetter) (hn : 2 ≤ as.length) (δ : ℝ≥0)
    (hδ : ∀ ξ, ‖m.symbol ξ - n.symbol ξ‖ ≤ δ) :
    ‖sourceRadialMarkedRelativeTrace Ω v τ hτ m as -
      sourceRadialMarkedRelativeTrace Ω v τ hτ n as‖ ≤
        δ * sourceRadialMarkContinuityConstant Ω v τ hτ as := by
  have hclass := sourceRadialWord_isTraceClass_of_length Ω hfinite v hτ as hn
  have hne : as ≠ [] := by intro he; subst as; simp at hn
  have hi := integrable_markedScalarRadialWord v (boundedSymbolSub m n) as hne
  have hnop := boundedSymbol_operator_sub_norm_le volume m n δ hδ
  have htrace : ‖operatorTrace ((m.operator volume - n.operator volume) *
      sourceRadialWordOperator Ω v τ hτ as)‖ ≤
        δ * traceNorm (sourceRadialWordOperator Ω v τ hτ as) :=
    ((norm_operatorTrace_le_traceNorm (hclass.comp_left _)).trans
      (traceNorm_comp_left_le hclass _)).trans
        (mul_le_mul_of_nonneg_right hnop ENNReal.toReal_nonneg)
  have hint : ‖∫ ξ : Point d, (m.symbol ξ - n.symbol ξ) * scalarRadialWord v as ξ‖ ≤
      δ * ∫ ξ : Point d, ‖scalarRadialWord v as ξ‖ := by
    apply (norm_integral_le_integral_norm (μ := volume) _).trans
    calc
      _ ≤ ∫ ξ : Point d, (δ : ℝ) * ‖scalarRadialWord v as ξ‖ :=
        integral_mono hi.norm ((scalarRadialWord_integrable v as hne).norm.const_mul _)
          (fun ξ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hδ ξ) (norm_nonneg _))
      _ = _ := integral_const_mul _ _
  rw [← sourceRadialMarkedRelativeTrace_sub Ω hfinite v hτ m n as hn]
  unfold sourceRadialMarkedRelativeTrace
  rw [boundedSymbolSub_operator]
  exact ((norm_sub_le _ _).trans
    (add_le_add htrace ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hint (norm_nonneg _))))).trans_eq (by
        unfold sourceRadialMarkContinuityConstant
        ring)

end HighDimensionalNeumannPolya
