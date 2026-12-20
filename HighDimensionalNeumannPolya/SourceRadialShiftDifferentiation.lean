module

public import HighDimensionalNeumannPolya.RadialSandwichShiftDifferentiation
public import HighDimensionalNeumannPolya.SourceRadialCoordinateIdentity

/-!
Nuclear radial shift derivatives of literal source words with at least
two kernels. The first two weights localize one trace-class sandwich;
all remaining weights are differentiated in operator norm.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem SourceRadialLetter.hasDerivAt_operator (a : SourceRadialLetter)
    (Ω : Opens (Point d)) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ) :
    HasDerivAt (fun s => a.operator Ω s τ hτ) (a.derivative.operator Ω v τ hτ) v := by
  have h := (a.weight.hasDerivAt_shiftedSymbol (d := d) v).mul
    (hasDerivAt_const v (a.kind.operator Ω τ hτ))
  simpa only [SourceRadialLetter.operator, SourceRadialLetter.derivative,
    mul_zero, add_zero, Pi.mul_apply] using! h

def sourceRadialShiftVariation (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (as : List SourceRadialLetter) : FreeL2 d →L[ℂ] FreeL2 d :=
  operatorWordVariation (SourceRadialLetter.operator Ω v τ hτ)
    (fun a => a.derivative.operator Ω v τ hτ) as

theorem hasDerivAt_sourceRadialWordOperator (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (as : List SourceRadialLetter) :
    HasDerivAt (fun s => sourceRadialWordOperator Ω s τ hτ as)
      (sourceRadialShiftVariation Ω v τ hτ as) v := by
  simpa only [sourceRadialWordOperator, sourceRadialShiftVariation, operatorWord] using!
    hasDerivAt_operatorWord (H := FreeL2 d)
      (fun (a : SourceRadialLetter) s => a.operator Ω s τ hτ)
      (fun a => a.derivative.operator Ω v τ hτ)
      as v (fun a _ => a.hasDerivAt_operator Ω v hτ)

theorem sourceRadialWord_isTraceClass_unrestricted (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : SourceRadialLetter) (as : List SourceRadialLetter) :
    IsTraceClass (sourceRadialWordOperator Ω v τ hτ (a :: b :: as)) := by
  have h := compactMomentumSourceWord_isTraceClass Ω hfinite hτ
    (CompactMomentumLetter.ofRadial a v) (CompactMomentumLetter.ofRadial b v)
    (as.map (fun a => CompactMomentumLetter.ofRadial a v))
  change IsTraceClass (compactMomentumSourceWord Ω τ hτ
    ((a :: b :: as).map (fun a => CompactMomentumLetter.ofRadial a v))) at h
  rwa [compactMomentumSourceWord_ofRadial] at h

def sourceRadialWordTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (a b : SourceRadialLetter) (as : List SourceRadialLetter) :
    TraceOperator (FreeL2 d) (FreeL2 d) :=
  ⟨sourceRadialWordOperator Ω v τ hτ (a :: b :: as),
    sourceRadialWord_isTraceClass_unrestricted Ω hfinite v hτ a b as⟩

theorem hasDerivAt_sourceRadialWordTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : SourceRadialLetter) (as : List SourceRadialLetter) :
    ∃ W : TraceOperator (FreeL2 d) (FreeL2 d),
      W.operator = sourceRadialShiftVariation Ω v τ hτ (a :: b :: as) ∧
      HasDerivAt (fun s => sourceRadialWordTrace Ω hfinite s τ hτ a b as) W v := by
  obtain ⟨D, hD, hd⟩ := hasDerivAt_radialSandwichTrace Ω hfinite a.kind
    a.weight b.weight v hτ
  let A : ℝ → TraceOperator (FreeL2 d) (FreeL2 d) :=
    fun s => radialSandwichTrace Ω hfinite a.kind a.weight b.weight s τ hτ
  let T : ℝ → FreeL2 d →L[ℂ] FreeL2 d := fun s => sourceRadialWordOperator Ω s τ hτ as
  let T' := sourceRadialShiftVariation Ω v τ hτ as
  have ht : HasDerivAt T T' v := hasDerivAt_sourceRadialWordOperator Ω v hτ as
  let B := b.kind.operator Ω τ hτ
  let W := TraceOperator.compRight (B * T v) D +
    TraceOperator.compRight (B * T') (A v)
  have hw := TraceOperator.hasDerivAt_compRight ((hasDerivAt_const v B).mul ht) hd
  simp only [zero_mul, zero_add] at hw
  change HasDerivAt (fun s => TraceOperator.compRight (B * T s) (A s)) W v at hw
  have he : W.operator = sourceRadialShiftVariation Ω v τ hτ (a :: b :: as) := by
    change D.operator * (B * T v) +
      ((a.weight.symbol v).operator volume * a.kind.operator Ω τ hτ *
        (b.weight.symbol v).operator volume) * (B * T') = _
    rw [hD]
    unfold radialSandwichShiftVariation sourceRadialShiftVariation operatorWordVariation
    change _ = a.derivative.operator Ω v τ hτ *
        (b.operator Ω v τ hτ * T v) +
      a.operator Ω v τ hτ *
        (b.derivative.operator Ω v τ hτ * T v + b.operator Ω v τ hτ * T')
    unfold SourceRadialLetter.operator SourceRadialLetter.derivative
    dsimp only [B]
    simp only [add_mul, mul_add, mul_assoc]
    abel
  refine ⟨W, he, ?_⟩
  have heq (s : ℝ) : TraceOperator.compRight (B * T s) (A s) =
      sourceRadialWordTrace Ω hfinite s τ hτ a b as := by
    apply TraceOperator.ext
    change ((a.weight.symbol s).operator volume * a.kind.operator Ω τ hτ *
        (b.weight.symbol s).operator volume) *
      (B * T s) = a.operator Ω s τ hτ * (b.operator Ω s τ hτ * T s)
    unfold SourceRadialLetter.operator
    dsimp only [B]
    simp only [mul_assoc]
  simpa only [heq] using hw

theorem hasDerivAt_sourceRadialWord_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : SourceRadialLetter) (as : List SourceRadialLetter) :
    IsTraceClass (sourceRadialShiftVariation Ω v τ hτ (a :: b :: as)) ∧
      HasDerivAt (fun s => operatorTrace (sourceRadialWordOperator Ω s τ hτ (a :: b :: as)))
        (operatorTrace (sourceRadialShiftVariation Ω v τ hτ (a :: b :: as))) v := by
  obtain ⟨W, hW, hw⟩ := hasDerivAt_sourceRadialWordTrace Ω hfinite v hτ a b as
  refine ⟨hW ▸ W.traceClass, ?_⟩
  have h := TraceOperator.hasDerivAt_trace hw
  simpa only [sourceRadialWordTrace, hW] using h

end HighDimensionalNeumannPolya
