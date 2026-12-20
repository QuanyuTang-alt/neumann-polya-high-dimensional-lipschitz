module

public import HighDimensionalNeumannPolya.SourceCoordinateIntegrationByParts
public import HighDimensionalNeumannPolya.PhysicalRadialDifferentiation

/-!
The source coordinate integration by parts identity specialized to
radial weights. Every differentiated position is retained in its
original order. Coordinate sums represent the physical momentum dot
products at the first and differentiated vertices.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def SourceRadialLetter.derivative (a : SourceRadialLetter) : SourceRadialLetter :=
  ⟨a.weight.derivative, a.kind⟩

namespace CompactMomentumLetter

theorem variation_zero (a : CompactMomentumLetter d) (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) (e : Point d) :
    a.variation Ω τ hτ e 0 = (a.directional e).base Ω τ hτ := by
  unfold variation base directional
  rw [zero_smul, translatedBoundedSymbol_zero_operator,
    CompactMomentumWeight.directional_operator]

theorem ofRadial_directional_base (a : SourceRadialLetter) (Ω : Opens (Point d))
    (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (j : Fin d) :
    ((ofRadial a v).directional (physicalCoordinateDirection j)).base Ω τ hτ =
      (-2 : ℂ) • ((ofRadial a.derivative v).coordinate j).base Ω τ hτ := by
  unfold base directional coordinate ofRadial SourceRadialLetter.derivative
  rw [CompactMomentumWeight.directional_operator,
    CompactRadialProfile.ofRadial_coordinate_directional_operator, smul_mul_assoc]

theorem ofRadial_coordinate_directional_base (a : SourceRadialLetter)
    (Ω : Opens (Point d)) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (j : Fin d) :
    (((ofRadial a v).directional (physicalCoordinateDirection j)).coordinate j).base Ω τ hτ =
      (-2 : ℂ) • (((ofRadial a.derivative v).coordinate j).coordinate j).base Ω τ hτ := by
  have he :
      (((CompactMomentumWeight.ofRadial (d := d) a.weight v).directional
        (physicalCoordinateDirection j)).coordinate j).symbol.operator volume =
      (-2 : ℂ) •
        (((CompactMomentumWeight.ofRadial a.weight.derivative v).coordinate j).coordinate j).symbol.operator
          volume := by
    rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
      ← boundedSymbolRealScale_operator]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    change (physicalMomentum ξ j : ℂ) *
        ((CompactMomentumWeight.ofRadial a.weight v).directionalSymbol
          (physicalCoordinateDirection j)).symbol ξ = _
    rw [CompactRadialProfile.ofRadial_directionalSymbol_eq,
      physicalMomentum_coordinateDirection_vector]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    change (physicalMomentum ξ j : ℂ) *
        ((↑(-2 * physicalMomentum ξ j) : ℂ) *
          (a.weight.derivative.symbol v).symbol ξ) =
      (↑(-2 : ℝ) : ℂ) *
        ((physicalMomentum ξ j : ℂ) *
          ((physicalMomentum ξ j : ℂ) * (a.weight.derivative.symbol v).symbol ξ))
    rw [Complex.ofReal_mul]
    ring
  change (((CompactMomentumWeight.ofRadial a.weight v).directional
      (physicalCoordinateDirection j)).coordinate j).symbol.operator volume *
      a.kind.operator Ω τ hτ =
    (-2 : ℂ) •
      ((((CompactMomentumWeight.ofRadial a.weight.derivative v).coordinate j).coordinate j).symbol.operator
        volume * a.kind.operator Ω τ hτ)
  rw [he, smul_mul_assoc]

end CompactMomentumLetter

def sourceRadialCoordinateVariation (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (j : Fin d) (as : List SourceRadialLetter) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  operatorWordVariation (SourceRadialLetter.operator Ω v τ hτ)
    (fun a => ((CompactMomentumLetter.ofRadial a.derivative v).coordinate j).base Ω τ hτ) as

theorem compactMomentumSourceWordVariation_ofRadial (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (j : Fin d) (as : List SourceRadialLetter) :
    compactMomentumSourceWordVariation Ω τ hτ (physicalCoordinateDirection j) 0
      (as.map (fun a => CompactMomentumLetter.ofRadial a v)) =
        (-2 : ℂ) • sourceRadialCoordinateVariation Ω v τ hτ j as := by
  induction as with
  | nil =>
    exact (smul_zero (A := FreeL2 d →L[ℂ] FreeL2 d) (-2 : ℂ)).symm
  | cons a as ih =>
    change (CompactMomentumLetter.ofRadial a v).variation Ω τ hτ
        (physicalCoordinateDirection j) 0 *
          translatedCompactMomentumSourceWord Ω τ hτ
            (0 • physicalCoordinateDirection j)
            (as.map (fun a => CompactMomentumLetter.ofRadial a v)) +
      (CompactMomentumLetter.ofRadial a v).translated Ω τ hτ
        (0 • physicalCoordinateDirection j) *
          compactMomentumSourceWordVariation Ω τ hτ (physicalCoordinateDirection j) 0
            (as.map (fun a => CompactMomentumLetter.ofRadial a v)) = _
    rw [zero_smul, CompactMomentumLetter.variation_zero,
      CompactMomentumLetter.ofRadial_directional_base,
      translatedCompactMomentumSourceWord_zero, compactMomentumSourceWord_ofRadial,
      CompactMomentumLetter.translated_zero, CompactMomentumLetter.ofRadial_base, ih]
    change _ = (-2 : ℂ) • (_ * sourceRadialWordOperator Ω v τ hτ as +
      a.operator Ω v τ hτ * sourceRadialCoordinateVariation Ω v τ hτ j as)
    simp only [smul_add, smul_mul_assoc, mul_smul_comm]

def sourceRadialDotCoordinate (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) (j : Fin d) : FreeL2 d →L[ℂ] FreeL2 d :=
  (((CompactMomentumLetter.ofRadial a.derivative v).coordinate j).coordinate j).base Ω τ hτ *
      sourceRadialWordOperator Ω v τ hτ as +
    ((CompactMomentumLetter.ofRadial a v).coordinate j).base Ω τ hτ *
      sourceRadialCoordinateVariation Ω v τ hτ j as

theorem sourceCoordinateRemainder_ofRadial (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) (j : Fin d) :
    sourceCoordinateRemainder Ω τ hτ (CompactMomentumLetter.ofRadial a v)
      (as.map (fun a => CompactMomentumLetter.ofRadial a v)) j
        (physicalCoordinateDirection j) =
      (-2 : ℂ) • sourceRadialDotCoordinate Ω v τ hτ a as j := by
  unfold sourceCoordinateRemainder sourceRadialDotCoordinate
  rw [CompactMomentumLetter.ofRadial_coordinate_directional_base,
    compactMomentumSourceWord_ofRadial, compactMomentumSourceWordVariation_ofRadial]
  simp only [smul_add, smul_mul_assoc, mul_smul_comm]

theorem sourceRadialDotCoordinate_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (a b : SourceRadialLetter)
    (as : List SourceRadialLetter) (j : Fin d) :
    IsTraceClass (sourceRadialDotCoordinate Ω v τ hτ a (b :: as) j) := by
  have h := sourceCoordinateRemainder_isTraceClass Ω hfinite hτ
    (CompactMomentumLetter.ofRadial a v) (CompactMomentumLetter.ofRadial b v)
    (as.map (fun a => CompactMomentumLetter.ofRadial a v)) j
    (physicalCoordinateDirection j)
  change IsTraceClass (sourceCoordinateRemainder Ω τ hτ
    (CompactMomentumLetter.ofRadial a v)
    ((b :: as).map (fun a => CompactMomentumLetter.ofRadial a v)) j
    (physicalCoordinateDirection j)) at h
  rw [sourceCoordinateRemainder_ofRadial] at h
  have hs := h.smul (-1 / 2 : ℂ)
  simpa only [smul_smul, show (-1 / 2 : ℂ) * (-2 : ℂ) = 1 by norm_num,
    one_smul] using hs

theorem sourceRadial_coordinate_integrationByParts (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (a b : SourceRadialLetter)
    (as : List SourceRadialLetter) (j : Fin d) :
    operatorTrace (sourceRadialWordOperator Ω v τ hτ (a :: b :: as)) =
      2 * operatorTrace (sourceRadialDotCoordinate Ω v τ hτ a (b :: as) j) := by
  have h := sourceCoordinate_integrationByParts Ω hfinite hτ
    (CompactMomentumLetter.ofRadial a v) (CompactMomentumLetter.ofRadial b v)
    (as.map (fun a => CompactMomentumLetter.ofRadial a v)) j
    (physicalCoordinateDirection j)
  change (physicalMomentum (physicalCoordinateDirection j) j : ℂ) *
      operatorTrace (compactMomentumSourceWord Ω τ hτ
        ((a :: b :: as).map (fun a => CompactMomentumLetter.ofRadial a v))) +
      operatorTrace (sourceCoordinateRemainder Ω τ hτ (CompactMomentumLetter.ofRadial a v)
        ((b :: as).map (fun a => CompactMomentumLetter.ofRadial a v)) j
          (physicalCoordinateDirection j)) = 0 at h
  rw [physicalMomentum_coordinateDirection, Complex.ofReal_one, one_mul,
    compactMomentumSourceWord_ofRadial, sourceCoordinateRemainder_ofRadial,
    operatorTrace_smul (sourceRadialDotCoordinate_isTraceClass Ω hfinite v hτ a b as j)] at h
  linear_combination h

theorem sourceRadial_dimension_integrationByParts (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (a b : SourceRadialLetter) (as : List SourceRadialLetter) :
    (d : ℂ) * operatorTrace (sourceRadialWordOperator Ω v τ hτ (a :: b :: as)) =
      2 * ∑ j : Fin d, operatorTrace (sourceRadialDotCoordinate Ω v τ hτ a (b :: as) j) := by
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl
    (fun j _ => sourceRadial_coordinate_integrationByParts Ω hfinite v hτ a b as j)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum] using hs

end HighDimensionalNeumannPolya
