module

public import HighDimensionalNeumannPolya.SmallMultiplierSourceTrace
public import HighDimensionalNeumannPolya.SourceRadialMarkedLinear

/-!
Literal replacement of a coefficient at the first vertex of a source
word. Exact multiplier identities remove the original endpoint cutoff;
no division by the original radial profile is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem integrable_markedScalarFrameWord (ε : ℝ≥0) (r : Point d) (v : ℝ)
    (m : BoundedSymbol (Point d)) (as : List SourceFrameCompactLetter)
    (hne : as ≠ []) (U : OrthogonalFrame d) :
    Integrable (fun ξ => m.symbol ξ * scalarFrameWord ε r v as U ξ) := by
  have hn : sourceFrameRadialLetters as ≠ [] := by
    intro h
    apply hne
    exact List.map_eq_nil_iff.mp h
  have h := integrable_markedScalarRadialWord v
    (boundedSymbolMul m (frameAngularSymbol ε r (sourceFrameAngularProduct as) U))
      (sourceFrameRadialLetters as) hn
  simp_rw [scalarFrameWord_eq_angular_product]
  simpa only [boundedSymbolMul, mul_assoc] using h

theorem sourceFrameMarkedRelativeTrace_sub (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (m n : BoundedSymbol (Point d)) (as : List SourceFrameCompactLetter)
    (hn : 2 ≤ as.length) (U : OrthogonalFrame d) :
    sourceFrameMarkedRelativeTrace Ω v τ hτ ε r (boundedSymbolSub m n) as U =
      sourceFrameMarkedRelativeTrace Ω v τ hτ ε r m as U -
        sourceFrameMarkedRelativeTrace Ω v τ hτ ε r n as U := by
  have hclass := sourceFrameCompactWord_isTraceClass_of_length Ω hfinite v hτ ε r as hn U
  have hne : as ≠ [] := by intro h; subst as; simp only [List.length_nil] at hn; omega
  have hm : IsTraceClass (m.operator volume *
      sourceFrameCompactWordOperator Ω v τ hτ ε r as U) := hclass.comp_left _
  have hn' : IsTraceClass (n.operator volume *
      sourceFrameCompactWordOperator Ω v τ hτ ε r as U) := hclass.comp_left _
  unfold sourceFrameMarkedRelativeTrace
  rw [boundedSymbolSub_operator, sub_mul, operatorTrace_sub hm hn']
  simp only [boundedSymbolSub, sub_mul]
  rw [integral_sub (integrable_markedScalarFrameWord ε r v m as hne U)
    (integrable_markedScalarFrameWord ε r v n as hne U)]
  ring

def sourceFrameCoefficientRelativeTrace (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : SourceFrameCompactLetter) (m : BoundedSymbol (Point d))
    (as : List SourceFrameCompactLetter) (U : OrthogonalFrame d) : ℂ :=
  operatorTrace (m.operator volume * a.kind.operator Ω τ hτ *
    sourceFrameCompactWordOperator Ω v τ hτ ε r as U) -
      sourceRadialFreeCoefficient Ω (sourceFrameRadialLetters (a :: as)) *
        ∫ ξ, m.symbol ξ * scalarFrameWord ε r v as U ξ

theorem sourceFrameCoefficientRelativeTrace_eq_marked (Ω : Opens (Point d))
    (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : SourceFrameCompactLetter) (m : BoundedSymbol (Point d))
    (as : List SourceFrameCompactLetter) (U : OrthogonalFrame d)
    (hcut : ∀ ξ, m.symbol ξ * (a.weight.symbol ε r v U).symbol ξ = m.symbol ξ) :
    sourceFrameCoefficientRelativeTrace Ω v τ hτ ε r a m as U =
      sourceFrameMarkedRelativeTrace Ω v τ hτ ε r m (a :: as) U := by
  have hop : m.operator volume * (a.weight.symbol ε r v U).operator volume =
      m.operator volume := by
    rw [← boundedSymbolMul_operator]
    exact BoundedSymbol.operator_eq_of_symbol_eq _ volume m hcut
  have hword : m.operator volume *
      sourceFrameCompactWordOperator Ω v τ hτ ε r (a :: as) U =
        m.operator volume * a.kind.operator Ω τ hτ *
          sourceFrameCompactWordOperator Ω v τ hτ ε r as U := by
    change m.operator volume * ((a.weight.symbol ε r v U).operator volume *
      a.kind.operator Ω τ hτ * sourceFrameCompactWordOperator Ω v τ hτ ε r as U) = _
    rw [← mul_assoc, ← mul_assoc, hop]
  have hscalar (ξ : Point d) : m.symbol ξ * scalarFrameWord ε r v (a :: as) U ξ =
      m.symbol ξ * scalarFrameWord ε r v as U ξ := by
    change m.symbol ξ * ((a.weight.symbol ε r v U).symbol ξ *
      scalarFrameWord ε r v as U ξ) = _
    rw [← mul_assoc, hcut]
  unfold sourceFrameCoefficientRelativeTrace sourceFrameMarkedRelativeTrace
  rw [hword]
  simp_rw [hscalar]

theorem sourceFrameCoefficientRelativeTrace_sub (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a b : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter)
    (m n : BoundedSymbol (Point d)) (U : OrthogonalFrame d)
    (hm : ∀ ξ, m.symbol ξ * (a.weight.symbol ε r v U).symbol ξ = m.symbol ξ)
    (hn : ∀ ξ, n.symbol ξ * (a.weight.symbol ε r v U).symbol ξ = n.symbol ξ) :
    sourceFrameCoefficientRelativeTrace Ω v τ hτ ε r a m (b :: as) U -
      sourceFrameCoefficientRelativeTrace Ω v τ hτ ε r a n (b :: as) U =
        sourceFrameMarkedRelativeTrace Ω v τ hτ ε r (boundedSymbolSub m n)
          (a :: b :: as) U := by
  rw [sourceFrameCoefficientRelativeTrace_eq_marked Ω v hτ ε r a m (b :: as) U hm,
    sourceFrameCoefficientRelativeTrace_eq_marked Ω v hτ ε r a n (b :: as) U hn]
  exact (sourceFrameMarkedRelativeTrace_sub Ω hfinite v hτ ε r m n _
    (by simp only [List.length_cons]; omega) U).symm

end HighDimensionalNeumannPolya
