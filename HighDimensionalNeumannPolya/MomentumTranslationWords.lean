module

public import HighDimensionalNeumannPolya.MomentumTranslations
public import HighDimensionalNeumannPolya.SourceRadialWords

/-!
Exact simultaneous translation of compact radial cyclic words.
The translated operators are multiplication by the literal translated
symbols, with the original position or damped kernel unchanged.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def translatedBoundedSymbol (y : Point d) (m : BoundedSymbol (Point d)) :
    BoundedSymbol (Point d) where
  symbol ξ := m.symbol (ξ + y)
  measurable := m.measurable.comp (measurable_id.add_const y)
  bound := m.bound
  norm_le ξ := m.norm_le (ξ + y)

theorem spatialTranslationCLM_mul_inverse (y : Point d) :
    spatialTranslationCLM y * spatialTranslationCLM (-y) = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have ht := (measurePreserving_add_right volume y).quasiMeasurePreserving.ae
    (spatialTranslation_coeFn (-y) f)
  filter_upwards [spatialTranslation_coeFn y (spatialTranslation (-y) f), ht]
    with x hx hy
  change spatialTranslation y (spatialTranslation (-y) f) x = f x
  rw [hx, hy]
  simp only [add_neg_cancel_right]

theorem spatialTranslationCLM_inverse_mul (y : Point d) :
    spatialTranslationCLM (-y) * spatialTranslationCLM y = 1 := by
  simpa only [neg_neg] using spatialTranslationCLM_mul_inverse (-y)

theorem spatialTranslationCLM_symbol (y : Point d) (m : BoundedSymbol (Point d)) :
    spatialTranslationCLM y * m.operator volume =
      (translatedBoundedSymbol y m).operator volume * spatialTranslationCLM y := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hm := (measurePreserving_add_right volume y).quasiMeasurePreserving.ae
    (m.operator_coeFn volume f)
  filter_upwards [spatialTranslation_coeFn y (m.operator volume f), hm,
    (translatedBoundedSymbol y m).operator_coeFn volume (spatialTranslation y f),
    spatialTranslation_coeFn y f] with x ht hm hn hf
  change spatialTranslation y (m.operator volume f) x =
    (translatedBoundedSymbol y m).operator volume (spatialTranslation y f) x
  rw [ht, hm, hn, hf]
  rfl

theorem spatialTranslationCLM_symbol_conjugate (y : Point d)
    (m : BoundedSymbol (Point d)) :
    spatialTranslationCLM y * m.operator volume * spatialTranslationCLM (-y) =
      (translatedBoundedSymbol y m).operator volume := by
  rw [spatialTranslationCLM_symbol, mul_assoc, spatialTranslationCLM_mul_inverse, mul_one]

theorem spatialTranslationCLM_radialKernel (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) (y : Point d) (kind : RadialKernelKind) :
    spatialTranslationCLM y * kind.operator Ω τ hτ =
      kind.operator Ω τ hτ * spatialTranslationCLM y := by
  apply ContinuousLinearMap.ext
  intro f
  cases kind with
  | position => exact spatialTranslation_positionProjection Ω y f
  | damped => exact spatialTranslation_dampedPositionOperator Ω hτ y f

section Algebra

variable {A β : Type*} [Monoid A]

theorem conjugation_list_prod (T R : A) (hTR : T * R = 1) (hRT : R * T = 1)
    (op : β → A) (as : List β) :
    T * (as.map op).prod * R = (as.map (fun a => T * op a * R)).prod := by
  induction as with
  | nil => simp only [List.map_nil, List.prod_nil, mul_one, hTR]
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← ih]
    simp only [mul_assoc, ← mul_assoc R T, hRT, one_mul]

end Algebra

def translatedSupportedRadialEdgeOperator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (y : Point d) (s : SupportedRadialEdge) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (translatedBoundedSymbol y (s.left.symbol v)).operator volume *
    s.kind.operator Ω τ hτ *
      (translatedBoundedSymbol y (s.right.symbol v)).operator volume

def translatedSupportedRadialWordOperator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (y : Point d) (as : List SupportedRadialEdge) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (as.map (translatedSupportedRadialEdgeOperator Ω v τ hτ y)).prod

theorem supportedRadialEdge_translation_conjugate (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (y : Point d) (s : SupportedRadialEdge) :
    spatialTranslationCLM y * s.operator Ω v τ hτ * spatialTranslationCLM (-y) =
      translatedSupportedRadialEdgeOperator Ω v τ hτ y s := by
  unfold SupportedRadialEdge.operator translatedSupportedRadialEdgeOperator
  rw [← mul_assoc, ← mul_assoc, spatialTranslationCLM_symbol]
  simp only [mul_assoc]
  rw [← mul_assoc (spatialTranslationCLM y), spatialTranslationCLM_radialKernel]
  simp only [mul_assoc]
  rw [← mul_assoc (spatialTranslationCLM y), spatialTranslationCLM_symbol_conjugate]

theorem supportedRadialWord_translation_conjugate (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (y : Point d) (as : List SupportedRadialEdge) :
    spatialTranslationCLM y * supportedRadialWordOperator Ω v τ hτ as *
      spatialTranslationCLM (-y) = translatedSupportedRadialWordOperator Ω v τ hτ y as := by
  unfold supportedRadialWordOperator translatedSupportedRadialWordOperator
  rw [conjugation_list_prod _ _ (spatialTranslationCLM_mul_inverse y)
    (spatialTranslationCLM_inverse_mul y)]
  simp only [supportedRadialEdge_translation_conjugate]

theorem translatedSupportedRadialWord_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (as : List SupportedRadialEdge) (hne : as ≠ []) {v t : ℝ}
    (hs : ∀ s ∈ as, s.Enclosed v t) {τ : ℝ≥0} (hτ : 0 < τ) (y : Point d) :
    IsTraceClass (translatedSupportedRadialWordOperator Ω v τ hτ y as) ∧
      operatorTrace (translatedSupportedRadialWordOperator Ω v τ hτ y as) =
        operatorTrace (supportedRadialWordOperator Ω v τ hτ as) := by
  have hA := supportedRadialWord_isTraceClass Ω hfinite as hne hs hτ
  rw [← supportedRadialWord_translation_conjugate]
  have hTA : IsTraceClass (spatialTranslationCLM y *
      supportedRadialWordOperator Ω v τ hτ as) := hA.comp_left _
  refine ⟨hTA.comp_right _, ?_⟩
  have h := operatorTrace_cyclic hTA (spatialTranslationCLM (-y))
  simp only [← ContinuousLinearMap.mul_def, ← mul_assoc,
    spatialTranslationCLM_inverse_mul, one_mul] at h
  exact h.symm

end HighDimensionalNeumannPolya
