module

public import HighDimensionalNeumannPolya.CompactMomentumWeights
public import HighDimensionalNeumannPolya.FiniteTraceWordDifferentiation

/-!
Actual compact momentum sandwiches and words, including coordinate
weights, are differentiable in nuclear norm. Their simultaneous
translation preserves the trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

structure CompactMomentumEdge (d : ℕ) where
  kind : RadialKernelKind
  left : CompactMomentumWeight d
  right : CompactMomentumWeight d

variable {d : ℕ}

namespace CompactMomentumEdge

def base (a : CompactMomentumEdge d) (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) : FreeL2 d →L[ℂ] FreeL2 d :=
  a.left.symbol.operator volume * a.kind.operator Ω τ hτ * a.right.symbol.operator volume

def translated (a : CompactMomentumEdge d) (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (y : Point d) : FreeL2 d →L[ℂ] FreeL2 d :=
  (translatedBoundedSymbol y a.left.symbol).operator volume * a.kind.operator Ω τ hτ *
    (translatedBoundedSymbol y a.right.symbol).operator volume

theorem translation_conjugate (a : CompactMomentumEdge d) (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) (y : Point d) :
    spatialTranslationCLM y * a.base Ω τ hτ * spatialTranslationCLM (-y) =
      a.translated Ω τ hτ y := by
  unfold base translated
  rw [← mul_assoc, ← mul_assoc, spatialTranslationCLM_symbol]
  simp only [mul_assoc]
  rw [← mul_assoc (spatialTranslationCLM y), spatialTranslationCLM_radialKernel]
  simp only [mul_assoc]
  rw [← mul_assoc (spatialTranslationCLM y), spatialTranslationCLM_symbol_conjugate]

theorem base_isTraceClass (a : CompactMomentumEdge d) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (a.base Ω τ hτ) := by
  let R := a.left.radius + a.right.radius
  obtain ⟨Q, hQ⟩ := radialKernel_fixedLocalization Ω hfinite hτ a.kind R
  have hl : ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ → a.left.symbol.symbol ξ = 0 := by
    intro ξ hξ
    apply a.left.symbol_zero_outside
    change (a.left.radius : ℝ) + a.right.radius < ‖ξ‖ at hξ
    linarith only [hξ, a.right.radius.coe_nonneg]
  have hr : ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ → a.right.symbol.symbol ξ = 0 := by
    intro ξ hξ
    apply a.right.symbol_zero_outside
    change (a.left.radius : ℝ) + a.right.radius < ‖ξ‖ at hξ
    linarith only [hξ, a.left.radius.coe_nonneg]
  unfold base
  rw [← hQ _ _ hl hr]
  exact (Q.traceClass.comp_left _).comp_right _

theorem translated_isTraceClass (a : CompactMomentumEdge d) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ) (y : Point d) :
    IsTraceClass (a.translated Ω τ hτ y) := by
  rw [← a.translation_conjugate Ω hτ y]
  exact ((a.base_isTraceClass Ω hfinite hτ).comp_left _).comp_right _

def translatedTrace (a : CompactMomentumEdge d) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (τ : ℝ≥0) (hτ : 0 < τ) (y : Point d) :
    TraceOperator (FreeL2 d) (FreeL2 d) :=
  ⟨a.translated Ω τ hτ y, a.translated_isTraceClass Ω hfinite hτ y⟩

def variation (a : CompactMomentumEdge d) (Ω : Opens (Point d))
    (τ : ℝ≥0) (hτ : 0 < τ) (e : Point d) (t : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  (translatedBoundedSymbol (t • e) (a.left.directionalSymbol e)).operator volume *
    a.kind.operator Ω τ hτ *
      (translatedBoundedSymbol (t • e) a.right.symbol).operator volume +
  (translatedBoundedSymbol (t • e) a.left.symbol).operator volume *
    a.kind.operator Ω τ hτ *
      (translatedBoundedSymbol (t • e) (a.right.directionalSymbol e)).operator volume

theorem hasDerivAt_translatedTrace (a : CompactMomentumEdge d) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (e : Point d) (t : ℝ) :
    ∃ D : TraceOperator (FreeL2 d) (FreeL2 d),
      D.operator = a.variation Ω τ hτ e t ∧
      HasDerivAt (fun s => a.translatedTrace Ω hfinite τ hτ (s • e)) D t := by
  let T := |t| + 1
  let R : ℝ≥0 := ⟨(a.left.radius : ℝ) + a.right.radius + T * ‖e‖,
    by dsimp only [T]; positivity⟩
  obtain ⟨Q, hQ⟩ := radialKernel_fixedLocalization Ω hfinite hτ a.kind R
  let l : ℝ → FreeL2 d →L[ℂ] FreeL2 d :=
    fun s => (translatedBoundedSymbol (s • e) a.left.symbol).operator volume
  let r : ℝ → FreeL2 d →L[ℂ] FreeL2 d :=
    fun s => (translatedBoundedSymbol (s • e) a.right.symbol).operator volume
  let l' := (translatedBoundedSymbol (t • e) (a.left.directionalSymbol e)).operator volume
  let r' := (translatedBoundedSymbol (t • e) (a.right.directionalSymbol e)).operator volume
  have hsl (s : ℝ) (hs : |s| ≤ T) : ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ →
      (translatedBoundedSymbol (s • e) a.left.symbol).symbol ξ = 0 := by
    intro ξ hξ
    apply a.left.translated_symbol_zero_outside e hs ξ
    change (a.left.radius : ℝ) + a.right.radius + T * ‖e‖ < ‖ξ‖ at hξ
    linarith only [hξ, a.right.radius.coe_nonneg]
  have hsr (s : ℝ) (hs : |s| ≤ T) : ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ →
      (translatedBoundedSymbol (s • e) a.right.symbol).symbol ξ = 0 := by
    intro ξ hξ
    apply a.right.translated_symbol_zero_outside e hs ξ
    change (a.left.radius : ℝ) + a.right.radius + T * ‖e‖ < ‖ξ‖ at hξ
    linarith only [hξ, a.left.radius.coe_nonneg]
  have ht : |t| ≤ T := by dsimp only [T]; linarith
  have hdl : ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ →
      (translatedBoundedSymbol (t • e) (a.left.directionalSymbol e)).symbol ξ = 0 := by
    intro ξ hξ
    apply a.left.translated_directional_zero_outside e ht ξ
    change (a.left.radius : ℝ) + a.right.radius + T * ‖e‖ < ‖ξ‖ at hξ
    linarith only [hξ, a.right.radius.coe_nonneg]
  have hdr : ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ →
      (translatedBoundedSymbol (t • e) (a.right.directionalSymbol e)).symbol ξ = 0 := by
    intro ξ hξ
    apply a.right.translated_directional_zero_outside e ht ξ
    change (a.left.radius : ℝ) + a.right.radius + T * ‖e‖ < ‖ξ‖ at hξ
    linarith only [hξ, a.left.radius.coe_nonneg]
  let D := TraceOperator.localizedSandwich Q l' (r t) +
    TraceOperator.localizedSandwich Q (l t) r'
  refine ⟨D, ?_, ?_⟩
  · change l' * Q.operator * r t + l t * Q.operator * r' = _
    rw [hQ _ _ hdl (hsr t ht), hQ _ _ (hsl t ht) hdr]
    rfl
  · have hder := TraceOperator.hasDerivAt_localizedSandwich Q
      (a.left.hasDerivAt_translatedSymbol t e) (a.right.hasDerivAt_translatedSymbol t e)
    apply hder.congr_of_eventuallyEq
    have hop : IsOpen {s : ℝ | |s| < T} := isOpen_lt continuous_abs continuous_const
    have hnear : ∀ᶠ s : ℝ in 𝓝 t, |s| < T :=
      hop.mem_nhds (show |t| < T by dsimp only [T]; linarith)
    filter_upwards [hnear] with s hs
    apply TraceOperator.ext
    exact (hQ _ _ (hsl s hs.le) (hsr s hs.le)).symm

end CompactMomentumEdge

def compactMomentumWord (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (as : List (CompactMomentumEdge d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  operatorWord (fun a => a.base Ω τ hτ) as

def translatedCompactMomentumWord (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (y : Point d) (as : List (CompactMomentumEdge d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  operatorWord (fun a => a.translated Ω τ hτ y) as

theorem compactMomentumWord_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (as : List (CompactMomentumEdge d)) (hne : as ≠ []) :
    IsTraceClass (compactMomentumWord Ω τ hτ as) := by
  cases as with
  | nil => exact (hne rfl).elim
  | cons a as => exact (a.base_isTraceClass Ω hfinite hτ).comp_right _

theorem compactMomentumWord_translation_conjugate (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) (y : Point d) (as : List (CompactMomentumEdge d)) :
    spatialTranslationCLM y * compactMomentumWord Ω τ hτ as * spatialTranslationCLM (-y) =
      translatedCompactMomentumWord Ω τ hτ y as := by
  unfold compactMomentumWord translatedCompactMomentumWord operatorWord
  rw [conjugation_list_prod _ _ (spatialTranslationCLM_mul_inverse y)
    (spatialTranslationCLM_inverse_mul y)]
  simp only [CompactMomentumEdge.translation_conjugate]

theorem translatedCompactMomentumWord_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (y : Point d) (as : List (CompactMomentumEdge d)) (hne : as ≠ []) :
    operatorTrace (translatedCompactMomentumWord Ω τ hτ y as) =
      operatorTrace (compactMomentumWord Ω τ hτ as) := by
  rw [← compactMomentumWord_translation_conjugate]
  have hA := compactMomentumWord_isTraceClass Ω hfinite hτ as hne
  have h := operatorTrace_cyclic (hA.comp_left (spatialTranslationCLM y))
    (spatialTranslationCLM (-y))
  simp only [← ContinuousLinearMap.mul_def, ← mul_assoc,
    spatialTranslationCLM_inverse_mul, one_mul] at h
  exact h.symm

def compactMomentumWordVariation (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (e : Point d) (t : ℝ) (as : List (CompactMomentumEdge d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  operatorWordVariation (fun a => a.translated Ω τ hτ (t • e))
    (fun a => a.variation Ω τ hτ e t) as

theorem hasDerivAt_translatedCompactMomentumWord_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (e : Point d) (t : ℝ) (as : List (CompactMomentumEdge d)) (hne : as ≠ []) :
    IsTraceClass (compactMomentumWordVariation Ω τ hτ e t as) ∧
      HasDerivAt (fun s => operatorTrace
        (translatedCompactMomentumWord Ω τ hτ (s • e) as))
        (operatorTrace (compactMomentumWordVariation Ω τ hτ e t as)) t := by
  let A : CompactMomentumEdge d → ℝ → TraceOperator (FreeL2 d) (FreeL2 d) :=
    fun a s => a.translatedTrace Ω hfinite τ hτ (s • e)
  let D : CompactMomentumEdge d → TraceOperator (FreeL2 d) (FreeL2 d) :=
    fun a => (a.hasDerivAt_translatedTrace Ω hfinite hτ e t).choose
  have hD (a : CompactMomentumEdge d) :
      (D a).operator = a.variation Ω τ hτ e t ∧ HasDerivAt (A a) (D a) t :=
    (a.hasDerivAt_translatedTrace Ω hfinite hτ e t).choose_spec
  obtain ⟨W, hW, hw⟩ := hasDerivAt_traceWord A D as hne t (fun a _ => (hD a).2)
  have he : W.operator = compactMomentumWordVariation Ω τ hτ e t as := by
    rw [hW]
    unfold compactMomentumWordVariation
    congr 1
    funext a
    exact (hD a).1
  refine ⟨he ▸ W.traceClass, ?_⟩
  have ht := TraceOperator.hasDerivAt_trace hw
  simpa only [traceWord_operator, he, A, CompactMomentumEdge.translatedTrace,
    translatedCompactMomentumWord] using ht

theorem compactMomentumWordVariation_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (e : Point d) (t : ℝ) (as : List (CompactMomentumEdge d)) (hne : as ≠ []) :
    operatorTrace (compactMomentumWordVariation Ω τ hτ e t as) = 0 := by
  have h := (hasDerivAt_translatedCompactMomentumWord_trace Ω hfinite hτ e t as hne).2
  have he : (fun s : ℝ => operatorTrace
      (translatedCompactMomentumWord Ω τ hτ (s • e) as)) =
      (fun _ => operatorTrace (compactMomentumWord Ω τ hτ as)) := by
    funext s
    exact translatedCompactMomentumWord_trace Ω hfinite hτ (s • e) as hne
  rw [he] at h
  exact h.unique (hasDerivAt_const t _)

end HighDimensionalNeumannPolya
