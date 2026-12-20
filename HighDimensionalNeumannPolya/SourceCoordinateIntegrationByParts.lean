module

public import HighDimensionalNeumannPolya.CompactMomentumSourceWords
public import HighDimensionalNeumannPolya.CoordinateWordIntegrationByParts

/-!
Coordinate integration by parts for the literal source cyclic word.
All derivative insertions are retained. At least two kernels give the
actual trace without any analytic cutoff representative.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

namespace CompactMomentumLetter

def coordinate (a : CompactMomentumLetter d) (j : Fin d) : CompactMomentumLetter d :=
  ⟨a.weight.coordinate j, a.kind⟩

def directional (a : CompactMomentumLetter d) (e : Point d) : CompactMomentumLetter d :=
  ⟨a.weight.directional e, a.kind⟩

@[simp] theorem translated_zero (a : CompactMomentumLetter d) (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) : a.translated Ω τ hτ 0 = a.base Ω τ hτ := by
  unfold translated base
  simp only [translatedBoundedSymbol_zero_operator]

theorem coordinate_variation_zero (a : CompactMomentumLetter d)
    (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ) (j : Fin d) (e : Point d) :
    (a.coordinate j).variation Ω τ hτ e 0 =
      (physicalMomentum e j : ℂ) • a.base Ω τ hτ +
        ((a.directional e).coordinate j).base Ω τ hτ := by
  unfold variation base coordinate directional
  rw [zero_smul, translatedBoundedSymbol_zero_operator,
    CompactMomentumWeight.coordinate_directional_operator]
  simp only [add_mul, smul_mul_assoc]

def ofRadial (a : SourceRadialLetter) (v : ℝ) : CompactMomentumLetter d :=
  ⟨CompactMomentumWeight.ofRadial a.weight v, a.kind⟩

theorem ofRadial_base (a : SourceRadialLetter) (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    (ofRadial (d := d) a v).base Ω τ hτ = a.operator Ω v τ hτ := by
  unfold ofRadial base SourceRadialLetter.operator
  rw [CompactMomentumWeight.ofRadial_operator]

end CompactMomentumLetter

theorem translatedCompactMomentumSourceWord_zero (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) (as : List (CompactMomentumLetter d)) :
    translatedCompactMomentumSourceWord Ω τ hτ 0 as = compactMomentumSourceWord Ω τ hτ as := by
  unfold translatedCompactMomentumSourceWord compactMomentumSourceWord operatorWord
  simp only [CompactMomentumLetter.translated_zero]

def sourceCoordinateRemainder (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (a : CompactMomentumLetter d) (as : List (CompactMomentumLetter d)) (j : Fin d) (e : Point d) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  ((a.directional e).coordinate j).base Ω τ hτ * compactMomentumSourceWord Ω τ hτ as +
    (a.coordinate j).base Ω τ hτ * compactMomentumSourceWordVariation Ω τ hτ e 0 as

theorem sourceCoordinateVariation_eq (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
    (a : CompactMomentumLetter d) (as : List (CompactMomentumLetter d)) (j : Fin d) (e : Point d) :
    compactMomentumSourceWordVariation Ω τ hτ e 0 (a.coordinate j :: as) =
      (physicalMomentum e j : ℂ) • compactMomentumSourceWord Ω τ hτ (a :: as) +
        sourceCoordinateRemainder Ω τ hτ a as j e := by
  change (a.coordinate j).variation Ω τ hτ e 0 *
      translatedCompactMomentumSourceWord Ω τ hτ (0 • e) as +
    (a.coordinate j).translated Ω τ hτ (0 • e) *
      compactMomentumSourceWordVariation Ω τ hτ e 0 as = _
  rw [zero_smul, CompactMomentumLetter.coordinate_variation_zero,
    CompactMomentumLetter.translated_zero, translatedCompactMomentumSourceWord_zero]
  change ((physicalMomentum e j : ℂ) • a.base Ω τ hτ +
      ((a.directional e).coordinate j).base Ω τ hτ) * compactMomentumSourceWord Ω τ hτ as +
      (a.coordinate j).base Ω τ hτ * compactMomentumSourceWordVariation Ω τ hτ e 0 as =
    (physicalMomentum e j : ℂ) • (a.base Ω τ hτ * compactMomentumSourceWord Ω τ hτ as) +
      sourceCoordinateRemainder Ω τ hτ a as j e
  unfold sourceCoordinateRemainder
  simp only [add_mul, smul_mul_assoc]
  abel

theorem sourceCoordinateRemainder_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : CompactMomentumLetter d) (as : List (CompactMomentumLetter d)) (j : Fin d) (e : Point d) :
    IsTraceClass (sourceCoordinateRemainder Ω τ hτ a (b :: as) j e) := by
  have hv := (hasDerivAt_translatedCompactMomentumSourceWord_trace Ω hfinite hτ e 0
    (a.coordinate j) b as).1
  have hb := compactMomentumSourceWord_isTraceClass Ω hfinite hτ a b as
  have he : sourceCoordinateRemainder Ω τ hτ a (b :: as) j e =
      compactMomentumSourceWordVariation Ω τ hτ e 0 (a.coordinate j :: b :: as) -
        (physicalMomentum e j : ℂ) • compactMomentumSourceWord Ω τ hτ (a :: b :: as) := by
    rw [sourceCoordinateVariation_eq]
    abel
  rw [he]
  exact hv.sub (hb.smul _)

theorem sourceCoordinate_integrationByParts (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : CompactMomentumLetter d) (as : List (CompactMomentumLetter d)) (j : Fin d) (e : Point d) :
    (physicalMomentum e j : ℂ) * operatorTrace (compactMomentumSourceWord Ω τ hτ (a :: b :: as)) +
      operatorTrace (sourceCoordinateRemainder Ω τ hτ a (b :: as) j e) = 0 := by
  have h := compactMomentumSourceWordVariation_trace_zero Ω hfinite hτ e 0
    (a.coordinate j) b as
  rw [sourceCoordinateVariation_eq] at h
  have hb := compactMomentumSourceWord_isTraceClass Ω hfinite hτ a b as
  rw [operatorTrace_add (hb.smul _) (sourceCoordinateRemainder_isTraceClass Ω hfinite hτ
    a b as j e), operatorTrace_smul hb] at h
  exact h

theorem compactMomentumSourceWord_ofRadial (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (as : List SourceRadialLetter) :
    compactMomentumSourceWord Ω τ hτ (as.map (fun a => CompactMomentumLetter.ofRadial a v)) =
      sourceRadialWordOperator Ω v τ hτ as := by
  unfold compactMomentumSourceWord operatorWord sourceRadialWordOperator
  simp only [List.map_map, Function.comp_def, CompactMomentumLetter.ofRadial_base]

theorem sourceCoordinate_dimension_integrationByParts (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : CompactMomentumLetter d) (as : List (CompactMomentumLetter d)) :
    (d : ℂ) * operatorTrace (compactMomentumSourceWord Ω τ hτ (a :: b :: as)) +
      ∑ j : Fin d, operatorTrace
        (sourceCoordinateRemainder Ω τ hτ a (b :: as) j (physicalCoordinateDirection j)) = 0 := by
  have hj (j : Fin d) := sourceCoordinate_integrationByParts Ω hfinite hτ
    a b as j (physicalCoordinateDirection j)
  simp only [physicalMomentum_coordinateDirection, Complex.ofReal_one, one_mul] at hj
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl (fun j _ => hj j)
  rw [Finset.sum_add_distrib] at hs
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_zero] using hs

end HighDimensionalNeumannPolya
