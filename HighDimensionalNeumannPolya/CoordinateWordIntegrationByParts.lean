module

public import HighDimensionalNeumannPolya.CompactMomentumEdges
public import HighDimensionalNeumannPolya.PhysicalRadialDifferentiation

/-!
Coordinate-weighted simultaneous translation gives an actual
integration-by-parts identity for compact momentum words. The
constant term is separated from all differentiated insertions.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem translatedBoundedSymbol_zero_operator (m : BoundedSymbol (Point d)) :
    (translatedBoundedSymbol 0 m).operator volume = m.operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  exact congrArg m.symbol (add_zero ξ)

namespace CompactMomentumEdge

def coordinateLeft (a : CompactMomentumEdge d) (j : Fin d) : CompactMomentumEdge d :=
  ⟨a.kind, a.left.coordinate j, a.right⟩

def leftDirectional (a : CompactMomentumEdge d) (e : Point d) : CompactMomentumEdge d :=
  ⟨a.kind, a.left.directional e, a.right⟩

def rightDirectional (a : CompactMomentumEdge d) (e : Point d) : CompactMomentumEdge d :=
  ⟨a.kind, a.left, a.right.directional e⟩

@[simp] theorem translated_zero (a : CompactMomentumEdge d) (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) :
    a.translated Ω τ hτ 0 = a.base Ω τ hτ := by
  unfold translated base
  simp only [translatedBoundedSymbol_zero_operator]

theorem variation_zero (a : CompactMomentumEdge d) (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) (e : Point d) :
    a.variation Ω τ hτ e 0 =
      (a.leftDirectional e).base Ω τ hτ + (a.rightDirectional e).base Ω τ hτ := by
  unfold variation base leftDirectional rightDirectional
  simp only [zero_smul, translatedBoundedSymbol_zero_operator,
    CompactMomentumWeight.directional_operator]

theorem coordinateLeft_leftDirectional_base (a : CompactMomentumEdge d)
    (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ) (j : Fin d) (e : Point d) :
    ((a.coordinateLeft j).leftDirectional e).base Ω τ hτ =
      (physicalMomentum e j : ℂ) • a.base Ω τ hτ +
        ((a.leftDirectional e).coordinateLeft j).base Ω τ hτ := by
  unfold base coordinateLeft leftDirectional
  rw [CompactMomentumWeight.directional_operator,
    CompactMomentumWeight.coordinate_directional_operator]
  simp only [add_mul, smul_mul_assoc]

end CompactMomentumEdge

theorem translatedCompactMomentumWord_zero (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) (as : List (CompactMomentumEdge d)) :
    translatedCompactMomentumWord Ω τ hτ 0 as = compactMomentumWord Ω τ hτ as := by
  unfold translatedCompactMomentumWord compactMomentumWord operatorWord
  simp only [CompactMomentumEdge.translated_zero]

def coordinateWordRemainder (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (a : CompactMomentumEdge d) (as : List (CompactMomentumEdge d)) (j : Fin d) (e : Point d) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  ((a.leftDirectional e).coordinateLeft j).base Ω τ hτ * compactMomentumWord Ω τ hτ as +
    ((a.coordinateLeft j).rightDirectional e).base Ω τ hτ *
      compactMomentumWord Ω τ hτ as +
    (a.coordinateLeft j).base Ω τ hτ * compactMomentumWordVariation Ω τ hτ e 0 as

theorem coordinateWordVariation_eq (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
    (a : CompactMomentumEdge d) (as : List (CompactMomentumEdge d)) (j : Fin d) (e : Point d) :
    compactMomentumWordVariation Ω τ hτ e 0 (a.coordinateLeft j :: as) =
      (physicalMomentum e j : ℂ) • compactMomentumWord Ω τ hτ (a :: as) +
        coordinateWordRemainder Ω τ hτ a as j e := by
  change (a.coordinateLeft j).variation Ω τ hτ e 0 *
      translatedCompactMomentumWord Ω τ hτ (0 • e) as +
    (a.coordinateLeft j).translated Ω τ hτ (0 • e) *
      compactMomentumWordVariation Ω τ hτ e 0 as = _
  rw [zero_smul, CompactMomentumEdge.variation_zero,
    CompactMomentumEdge.translated_zero, translatedCompactMomentumWord_zero,
    CompactMomentumEdge.coordinateLeft_leftDirectional_base]
  change ((physicalMomentum e j : ℂ) • a.base Ω τ hτ +
      ((a.leftDirectional e).coordinateLeft j).base Ω τ hτ +
        ((a.coordinateLeft j).rightDirectional e).base Ω τ hτ) *
      compactMomentumWord Ω τ hτ as +
        (a.coordinateLeft j).base Ω τ hτ * compactMomentumWordVariation Ω τ hτ e 0 as =
    (physicalMomentum e j : ℂ) • (a.base Ω τ hτ * compactMomentumWord Ω τ hτ as) +
      coordinateWordRemainder Ω τ hτ a as j e
  unfold coordinateWordRemainder
  simp only [add_mul, smul_mul_assoc]
  abel

theorem coordinateWordRemainder_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (a : CompactMomentumEdge d) (as : List (CompactMomentumEdge d)) (j : Fin d) (e : Point d) :
    IsTraceClass (coordinateWordRemainder Ω τ hτ a as j e) := by
  unfold coordinateWordRemainder
  have hl := ((a.leftDirectional e).coordinateLeft j).base_isTraceClass Ω hfinite hτ
  have hr := ((a.coordinateLeft j).rightDirectional e).base_isTraceClass Ω hfinite hτ
  have ht := (a.coordinateLeft j).base_isTraceClass Ω hfinite hτ
  exact ((hl.comp_right _).add (hr.comp_right _)).add (ht.comp_right _)

theorem coordinateWord_integrationByParts (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (a : CompactMomentumEdge d) (as : List (CompactMomentumEdge d)) (j : Fin d) (e : Point d) :
    (physicalMomentum e j : ℂ) * operatorTrace (compactMomentumWord Ω τ hτ (a :: as)) +
      operatorTrace (coordinateWordRemainder Ω τ hτ a as j e) = 0 := by
  have h := compactMomentumWordVariation_trace_zero Ω hfinite hτ e 0
    (a.coordinateLeft j :: as) (List.cons_ne_nil _ _)
  rw [coordinateWordVariation_eq] at h
  have hbase := compactMomentumWord_isTraceClass Ω hfinite hτ
    (a :: as) (List.cons_ne_nil _ _)
  rw [operatorTrace_add (hbase.smul _) (coordinateWordRemainder_isTraceClass Ω hfinite hτ
    a as j e), operatorTrace_smul hbase] at h
  exact h

end HighDimensionalNeumannPolya
