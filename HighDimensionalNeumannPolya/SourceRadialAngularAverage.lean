module

public import HighDimensionalNeumannPolya.AngularSymbolMean
public import HighDimensionalNeumannPolya.FreeRadialCorrectionWords
public import HighDimensionalNeumannPolya.SourceRadialTraceBounds

/-!
Exact Haar averaging of a single angular insertion into a literal
radial source word, including its genuine free trace. The remaining
word is unchanged and all angular evaluations use the same frame.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceRadialMarkedRelativeTrace (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (m : BoundedSymbol (Point d))
    (as : List SourceRadialLetter) : ℂ :=
  operatorTrace (m.operator volume * sourceRadialWordOperator Ω v τ hτ as) -
    sourceRadialFreeCoefficient Ω as *
      ∫ ξ : Point d, m.symbol ξ * scalarRadialWord v as ξ

def sourceRadialAngularRelativeTrace (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (as : List SourceRadialLetter) (U : OrthogonalFrame d) : ℂ :=
  sourceRadialMarkedRelativeTrace Ω v τ hτ (frameAngularSymbol ε r a U) as

theorem integral_sourceRadialAngularRelativeTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (as : List SourceRadialLetter) (hn : 2 ≤ as.length) :
    Integrable (sourceRadialAngularRelativeTrace Ω v τ hτ ε r a as) (frameAverage d) ∧
      (∫ U, sourceRadialAngularRelativeTrace Ω v τ hτ ε r a as U ∂frameAverage d) =
        sourceRadialMarkedRelativeTrace Ω v τ hτ (averagedFrameAngularSymbol ε r a) as := by
  have hclass := sourceRadialWord_isTraceClass_of_length Ω hfinite v hτ as hn
  have ht := trace_frameAngularSymbol_integral ε r a
    (sourceRadialWordOperator Ω v τ hτ as) hclass
  have hne : as ≠ [] := by intro h; subst as; simp at hn
  have hf := integral_frameAngularValue_mul ε r a (h := scalarRadialWord v as)
    ((scalarRadialWord_jointContinuous as).comp (continuous_const.prodMk continuous_id)).measurable
    (scalarRadialWord_integrable v as hne)
  refine ⟨ht.1.sub (hf.1.const_mul (sourceRadialFreeCoefficient Ω as)), ?_⟩
  change (∫ U, operatorTrace ((frameAngularSymbol ε r a U).operator volume *
    sourceRadialWordOperator Ω v τ hτ as) -
      sourceRadialFreeCoefficient Ω as *
        (∫ ξ : Point d, (frameAngularValue ε r a U ξ : ℂ) * scalarRadialWord v as ξ)
          ∂frameAverage d) = _
  rw [integral_sub ht.1 (hf.1.const_mul _), integral_const_mul, ht.2, hf.2]
  rfl

theorem sourceRadialMarkedRelativeTrace_eq_of_symbol_mul (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (m n : BoundedSymbol (Point d))
    (a : SourceRadialLetter) (as : List SourceRadialLetter)
    (he : ∀ ξ : Point d, m.symbol ξ * (a.weight.symbol v).symbol ξ =
      n.symbol ξ * (a.weight.symbol v).symbol ξ) :
    sourceRadialMarkedRelativeTrace Ω v τ hτ m (a :: as) =
      sourceRadialMarkedRelativeTrace Ω v τ hτ n (a :: as) := by
  have hop : m.operator volume * (a.weight.symbol v).operator volume =
      n.operator volume * (a.weight.symbol v).operator volume := by
    simp only [← boundedSymbolMul_operator]
    exact BoundedSymbol.operator_eq_of_symbol_eq _ volume _ he
  have hword : m.operator volume * sourceRadialWordOperator Ω v τ hτ (a :: as) =
      n.operator volume * sourceRadialWordOperator Ω v τ hτ (a :: as) := by
    simp only [sourceRadialWordOperator, List.map_cons, List.prod_cons,
      SourceRadialLetter.operator, ← mul_assoc]
    rw [hop]
  have hfree : (∫ ξ : Point d, m.symbol ξ * scalarRadialWord v (a :: as) ξ) =
      ∫ ξ : Point d, n.symbol ξ * scalarRadialWord v (a :: as) ξ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ => by
      simp only [scalarRadialWord, List.map_cons, List.prod_cons, ← mul_assoc]
      rw [he ξ]
  rw [sourceRadialMarkedRelativeTrace, sourceRadialMarkedRelativeTrace, hword, hfree]

end HighDimensionalNeumannPolya
