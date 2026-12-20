module

public import HighDimensionalNeumannPolya.SourceRadialAngularAverage
public import HighDimensionalNeumannPolya.BoundedSymbolLinear

/-!
Linearity of genuine marked relative source traces. All integrability
and trace-class facts are proved before subtracting traces.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def boundedSymbolScalar {α : Type*} [MeasurableSpace α] (z : ℂ) : BoundedSymbol α where
  symbol _ := z
  measurable := measurable_const
  bound := ⟨‖z‖, norm_nonneg _⟩
  norm_le _ := le_rfl

theorem boundedSymbolScalar_operator {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (z : ℂ) :
    (boundedSymbolScalar (α := α) z).operator μ = z • 1 := by
  apply ContinuousLinearMap.ext
  intro f
  change (boundedSymbolScalar z).operator μ f = z • f
  apply Lp.ext
  filter_upwards [(boundedSymbolScalar z).operator_coeFn μ f, Lp.coeFn_smul z f] with x hx hz
  rw [hx, hz]
  rfl

theorem integrable_markedScalarRadialWord (v : ℝ) (m : BoundedSymbol (Point d))
    (as : List SourceRadialLetter) (hne : as ≠ []) :
    Integrable (fun ξ : Point d => m.symbol ξ * scalarRadialWord v as ξ) :=
  (scalarRadialWord_integrable v as hne).bdd_mul m.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall m.norm_le)

theorem sourceRadialMarkedRelativeTrace_sub (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (m n : BoundedSymbol (Point d))
    (as : List SourceRadialLetter) (hn : 2 ≤ as.length) :
    sourceRadialMarkedRelativeTrace Ω v τ hτ (boundedSymbolSub m n) as =
      sourceRadialMarkedRelativeTrace Ω v τ hτ m as -
        sourceRadialMarkedRelativeTrace Ω v τ hτ n as := by
  have hclass := sourceRadialWord_isTraceClass_of_length Ω hfinite v hτ as hn
  have hne : as ≠ [] := by intro h; subst as; simp at hn
  have hm : IsTraceClass (m.operator volume * sourceRadialWordOperator Ω v τ hτ as) :=
    hclass.comp_left _
  have hn' : IsTraceClass (n.operator volume * sourceRadialWordOperator Ω v τ hτ as) :=
    hclass.comp_left _
  unfold sourceRadialMarkedRelativeTrace
  rw [boundedSymbolSub_operator, sub_mul, operatorTrace_sub hm hn']
  simp only [boundedSymbolSub, sub_mul]
  rw [integral_sub (integrable_markedScalarRadialWord v m as hne)
    (integrable_markedScalarRadialWord v n as hne)]
  ring

theorem sourceRadialMarkedRelativeTrace_scalar (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (z : ℂ)
    (a b : SourceRadialLetter) (as : List SourceRadialLetter) :
    sourceRadialMarkedRelativeTrace Ω v τ hτ (boundedSymbolScalar z) (a :: b :: as) =
      z * sourceRadialRelativeTrace Ω v τ hτ a b as := by
  have hclass := sourceRadialWord_isTraceClass_of_length Ω hfinite v hτ
    (a :: b :: as) (by simp only [List.length_cons]; omega)
  unfold sourceRadialMarkedRelativeTrace
  rw [boundedSymbolScalar_operator, smul_mul_assoc, one_mul, operatorTrace_smul hclass]
  simp only [boundedSymbolScalar, integral_const_mul, sourceRadialRelativeTrace,
    sourceRadialFreeTrace]
  ring

end HighDimensionalNeumannPolya
