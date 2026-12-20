module

public import HighDimensionalNeumannPolya.CompactMomentumEdges

/-!
Literal source words m₁K₁...mₙKₙ. Two compact weights give a
trace-class sandwich, so words with at least two kernels can be
differentiated in nuclear norm without adding a moving cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

structure CompactMomentumLetter (d : ℕ) where
  weight : CompactMomentumWeight d
  kind : RadialKernelKind

variable {d : ℕ}

namespace CompactMomentumLetter

def base (a : CompactMomentumLetter d) (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d := a.weight.symbol.operator volume * a.kind.operator Ω τ hτ

def translated (a : CompactMomentumLetter d) (Ω : Opens (Point d)) (τ : ℝ≥0)
    (hτ : 0 < τ) (y : Point d) : FreeL2 d →L[ℂ] FreeL2 d :=
  (translatedBoundedSymbol y a.weight.symbol).operator volume * a.kind.operator Ω τ hτ

def variation (a : CompactMomentumLetter d) (Ω : Opens (Point d)) (τ : ℝ≥0)
    (hτ : 0 < τ) (e : Point d) (t : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  (translatedBoundedSymbol (t • e) (a.weight.directionalSymbol e)).operator volume *
    a.kind.operator Ω τ hτ

theorem translation_conjugate (a : CompactMomentumLetter d) (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) (y : Point d) :
    spatialTranslationCLM y * a.base Ω τ hτ * spatialTranslationCLM (-y) =
      a.translated Ω τ hτ y := by
  unfold base translated
  rw [← mul_assoc, spatialTranslationCLM_symbol]
  simp only [mul_assoc]
  rw [← mul_assoc (spatialTranslationCLM y), spatialTranslationCLM_radialKernel,
    mul_assoc, spatialTranslationCLM_mul_inverse, mul_one]

theorem hasDerivAt_translated (a : CompactMomentumLetter d) (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) (e : Point d) (t : ℝ) :
    HasDerivAt (fun s => a.translated Ω τ hτ (s • e)) (a.variation Ω τ hτ e t) t := by
  have h := (a.weight.hasDerivAt_translatedSymbol t e).mul
    (hasDerivAt_const t (a.kind.operator Ω τ hτ))
  simpa only [mul_zero, add_zero, Pi.mul_apply] using! h

end CompactMomentumLetter

def compactMomentumSourceWord (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (as : List (CompactMomentumLetter d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  operatorWord (fun a => a.base Ω τ hτ) as

def translatedCompactMomentumSourceWord (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (y : Point d) (as : List (CompactMomentumLetter d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  operatorWord (fun a => a.translated Ω τ hτ y) as

def compactMomentumSourceWordVariation (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (e : Point d) (t : ℝ) (as : List (CompactMomentumLetter d)) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  operatorWordVariation (fun a => a.translated Ω τ hτ (t • e))
    (fun a => a.variation Ω τ hτ e t) as

def compactMomentumSourcePair (a b : CompactMomentumLetter d) : CompactMomentumEdge d :=
  ⟨a.kind, a.weight, b.weight⟩

theorem compactMomentumSourceWord_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : CompactMomentumLetter d) (as : List (CompactMomentumLetter d)) :
    IsTraceClass (compactMomentumSourceWord Ω τ hτ (a :: b :: as)) := by
  have h := ((compactMomentumSourcePair a b).base_isTraceClass Ω hfinite hτ).comp_right
    (b.kind.operator Ω τ hτ * compactMomentumSourceWord Ω τ hτ as)
  convert h using 1
  change a.weight.symbol.operator volume * a.kind.operator Ω τ hτ *
      (b.weight.symbol.operator volume * b.kind.operator Ω τ hτ *
        compactMomentumSourceWord Ω τ hτ as) =
    (a.weight.symbol.operator volume * a.kind.operator Ω τ hτ * b.weight.symbol.operator volume) *
      (b.kind.operator Ω τ hτ * compactMomentumSourceWord Ω τ hτ as)
  simp only [mul_assoc]

theorem compactMomentumSourceWord_translation_conjugate (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) (y : Point d) (as : List (CompactMomentumLetter d)) :
    spatialTranslationCLM y * compactMomentumSourceWord Ω τ hτ as * spatialTranslationCLM (-y) =
      translatedCompactMomentumSourceWord Ω τ hτ y as := by
  unfold compactMomentumSourceWord translatedCompactMomentumSourceWord operatorWord
  rw [conjugation_list_prod _ _ (spatialTranslationCLM_mul_inverse y)
    (spatialTranslationCLM_inverse_mul y)]
  simp only [CompactMomentumLetter.translation_conjugate]

theorem hasDerivAt_translatedCompactMomentumSourceWord_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (e : Point d) (t : ℝ) (a b : CompactMomentumLetter d)
    (as : List (CompactMomentumLetter d)) :
    IsTraceClass (compactMomentumSourceWordVariation Ω τ hτ e t (a :: b :: as)) ∧
      HasDerivAt (fun s => operatorTrace
        (translatedCompactMomentumSourceWord Ω τ hτ (s • e) (a :: b :: as)))
        (operatorTrace (compactMomentumSourceWordVariation Ω τ hτ e t (a :: b :: as))) t := by
  let q := compactMomentumSourcePair a b
  obtain ⟨D, hD, hd⟩ := q.hasDerivAt_translatedTrace Ω hfinite hτ e t
  let A : ℝ → TraceOperator (FreeL2 d) (FreeL2 d) :=
    fun s => q.translatedTrace Ω hfinite τ hτ (s • e)
  let T : ℝ → FreeL2 d →L[ℂ] FreeL2 d :=
    fun s => translatedCompactMomentumSourceWord Ω τ hτ (s • e) as
  let T' := compactMomentumSourceWordVariation Ω τ hτ e t as
  have ht : HasDerivAt T T' t := by
    exact hasDerivAt_operatorWord (H := FreeL2 d)
      (fun c s => c.translated Ω τ hτ (s • e)) (fun c => c.variation Ω τ hτ e t)
      as t (fun c _ => c.hasDerivAt_translated Ω hτ e t)
  let B := b.kind.operator Ω τ hτ
  let W := TraceOperator.compRight (B * T t) D +
    TraceOperator.compRight (B * T') (A t)
  have hw := TraceOperator.hasDerivAt_compRight ((hasDerivAt_const t B).mul ht) hd
  simp only [zero_mul, zero_add] at hw
  change HasDerivAt (fun s => TraceOperator.compRight (B * T s) (A s)) W t at hw
  have he : W.operator = compactMomentumSourceWordVariation Ω τ hτ e t (a :: b :: as) := by
    change D.operator * (B * T t) + q.translated Ω τ hτ (t • e) * (B * T') = _
    rw [hD]
    unfold compactMomentumSourceWordVariation operatorWordVariation
    change (q.variation Ω τ hτ e t) * (B * T t) +
      q.translated Ω τ hτ (t • e) * (B * T') =
      a.variation Ω τ hτ e t *
        (b.translated Ω τ hτ (t • e) * T t) +
      a.translated Ω τ hτ (t • e) *
        (b.variation Ω τ hτ e t * T t + b.translated Ω τ hτ (t • e) * T')
    unfold CompactMomentumEdge.variation CompactMomentumEdge.translated
      CompactMomentumLetter.variation CompactMomentumLetter.translated q compactMomentumSourcePair
    dsimp only [B]
    simp only [add_mul, mul_add, mul_assoc]
    abel
  refine ⟨he ▸ W.traceClass, ?_⟩
  have hf := TraceOperator.hasDerivAt_trace hw
  have heq (s : ℝ) :
      (TraceOperator.compRight (B * T s) (A s)).operator =
        translatedCompactMomentumSourceWord Ω τ hτ (s • e) (a :: b :: as) := by
    change q.translated Ω τ hτ (s • e) * (B * T s) =
      a.translated Ω τ hτ (s • e) * (b.translated Ω τ hτ (s • e) * T s)
    unfold CompactMomentumEdge.translated CompactMomentumLetter.translated q compactMomentumSourcePair
    dsimp only [B]
    simp only [mul_assoc]
  simpa only [heq, he] using hf

theorem compactMomentumSourceWordVariation_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (e : Point d) (t : ℝ) (a b : CompactMomentumLetter d)
    (as : List (CompactMomentumLetter d)) :
    operatorTrace (compactMomentumSourceWordVariation Ω τ hτ e t (a :: b :: as)) = 0 := by
  have h := (hasDerivAt_translatedCompactMomentumSourceWord_trace Ω hfinite hτ e t a b as).2
  have hc := compactMomentumSourceWord_isTraceClass Ω hfinite hτ a b as
  have heq : (fun s : ℝ => operatorTrace
      (translatedCompactMomentumSourceWord Ω τ hτ (s • e) (a :: b :: as))) =
      (fun _ => operatorTrace (compactMomentumSourceWord Ω τ hτ (a :: b :: as))) := by
    funext s
    rw [← compactMomentumSourceWord_translation_conjugate]
    have ht := operatorTrace_cyclic (hc.comp_left (spatialTranslationCLM (s • e)))
      (spatialTranslationCLM (-(s • e)))
    simp only [← ContinuousLinearMap.mul_def, ← mul_assoc,
      spatialTranslationCLM_inverse_mul, one_mul] at ht
    exact ht.symm
  rw [heq] at h
  exact h.unique (hasDerivAt_const t _)

end HighDimensionalNeumannPolya
