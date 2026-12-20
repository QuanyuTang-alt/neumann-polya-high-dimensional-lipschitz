module

public import HighDimensionalNeumannPolya.PrimaryRowOperators
public import HighDimensionalNeumannPolya.OriginalSignedEndpointModels
public import Mathlib.Order.Interval.Finset.Fin

/-!
The literal k b_i U_in J and X k b_i U_in J endpoints have controlled
physical source factors, the correct ordinary or central support band,
and exact identities with the original L² multipliers.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def primaryCompleteRowBand
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length) : Finset (Fin d) :=
  match primaryRowLabel (primarySignedSteps (List.finRange d)) i with
  | none => Finset.univ
  | some q => Finset.Iio q.1

theorem primaryCompleteRowBand_card_index
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length) :
    (primaryCompleteRowBand i).card + 1 =
      primaryRowIndex (primarySignedSteps (List.finRange d)).length i := by
  cases h : primaryRowLabel (primarySignedSteps (List.finRange d)) i with
  | none =>
    have hi := (primaryRowLabel_none_iff _ i).mp h
    rw [hi]
    rw [primaryCompleteSplitting_central_index]
    simp only [primaryCompleteRowBand, primaryRowLabel_central, Finset.card_univ,
      Fintype.card_fin]
  | some q =>
    rw [primaryCompleteRowIndex_eq_coordinate i q h]
    simp only [primaryCompleteRowBand, h, Fin.card_Iio]

theorem primaryCompleteOutputWeight_band
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length) :
    PhysicalBandSupported (primaryCompleteRowBand i)
      (primaryOutputWeight (primarySignedSteps (List.finRange d)) i) := by
  cases h : primaryRowLabel (primarySignedSteps (List.finRange d)) i with
  | none =>
    have hi := (primaryRowLabel_none_iff _ i).mp h
    rw [hi, primaryCompleteOutputWeight_central]
    simpa only [primaryCompleteRowBand, primaryRowLabel_central] using
      (primaryCentralWeight_band (d := d))
  | some q =>
    rw [primaryCompleteOutputWeight_ordinary i q h]
    have he : primaryCompleteRowBand i =
        Finset.univ.filter (fun j : Fin d => j < q.1) := by
      simp only [primaryCompleteRowBand, h]
      ext j
      simp
    rw [he]
    exact actualPrimaryOrdinaryHigh_band q.1 q.2

theorem primaryCompleteOutputWeight_active
    (i : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (q : PrimaryAngularStep d)
    (h : primaryRowLabel (primarySignedSteps (List.finRange d)) i = some q)
    (y : Point d) (hy : primaryOutputWeight (primarySignedSteps (List.finRange d)) i y ≠ 0) :
    1 / 25 ≤ signedPrimaryCoordinate q y := by
  rw [primaryCompleteOutputWeight_ordinary i q h] at hy
  exact actualPrimaryOrdinaryHigh_active q.1 q.2 y hy

def primaryRowEndpointFactor (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (qs : List (PrimaryAngularStep d)) (i n : PrimarySlots qs.length)
    (J : ComplexSourceFactor ε t d) : SupportedComplexSourceFactor ε t d where
  factor := physicalSignedEndpointFactor ε ha t (primaryOutputWeight qs i)
    (by positivity : 0 ≤ (2 * primaryRowIndex qs.length i : ℕ) *
      (primaryAngularDerivativeBound : ℝ))
    (primaryOutputWeight_contDiff qs i)
    (fun y => by simpa only [← Real.norm_eq_abs] using primaryOutputWeight_norm_le qs i y)
    (primaryOutputWeight_fderiv_le_twice_index qs i)
    ((primaryEntryAngularSourceFactor ε t qs i n).mul J)
  source := physicalSignedEndpoint_sourceSupported ε ha t _ _

def primaryRowXEndpointFactor (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (qs : List (PrimaryAngularStep d)) (i n : PrimarySlots qs.length)
    (J : ComplexSourceFactor ε t d) : SupportedComplexSourceFactor ε t d where
  factor := physicalSignedXEndpointFactor ε ha t (primaryOutputWeight qs i)
    (by positivity : 0 ≤ (2 * primaryRowIndex qs.length i : ℕ) *
      (primaryAngularDerivativeBound : ℝ))
    (primaryOutputWeight_contDiff qs i)
    (fun y => by simpa only [← Real.norm_eq_abs] using primaryOutputWeight_norm_le qs i y)
    (primaryOutputWeight_fderiv_le_twice_index qs i)
    ((primaryEntryAngularSourceFactor ε t qs i n).mul J)
  source := physicalSignedXEndpoint_sourceSupported ε ha t _ _

theorem primaryRowEndpointFactor_value (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (qs : List (PrimaryAngularStep d)) (i n : PrimarySlots qs.length)
    (J : ComplexSourceFactor ε t d) (y : Point d) :
    (primaryRowEndpointFactor ε ha t qs i n J).factor.value y =
      (physicalRootSymbol ε a t y : ℂ) * (primaryOutputWeight qs i y : ℂ) *
        (primarySplittingMatrix qs y i n : ℂ) * J.value y := by
  change (physicalRootSymbol ε a t y : ℂ) * (primaryOutputWeight qs i y : ℂ) *
    ((primarySplittingMatrix qs y i n : ℂ) * J.value y) = _
  ring

theorem primaryRowXEndpointFactor_value (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (qs : List (PrimaryAngularStep d)) (i n : PrimarySlots qs.length)
    (J : ComplexSourceFactor ε t d) (y : Point d) :
    (primaryRowXEndpointFactor ε ha t qs i n J).factor.value y =
      (physicalXSymbol ε ((d : ℝ) / 2) t y : ℂ) *
        (primaryRowEndpointFactor ε ha t qs i n J).factor.value y := rfl

theorem primaryRowEndpointFactor_degree (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (qs : List (PrimaryAngularStep d)) (i n : PrimarySlots qs.length)
    (J : ComplexSourceFactor ε t d) :
    (primaryRowEndpointFactor ε ha t qs i n J).factor.degree = 1 + J.degree := by
  change (1 + 0) + (0 + J.degree) = _
  omega

theorem primaryRowXEndpointFactor_degree (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (qs : List (PrimaryAngularStep d)) (i n : PrimarySlots qs.length)
    (J : ComplexSourceFactor ε t d) :
    (primaryRowXEndpointFactor ε ha t qs i n J).factor.degree = 2 + J.degree := by
  change 1 + ((1 + 0) + (0 + J.degree)) = _
  omega

theorem primaryCompleteRowEndpointFactor_band (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ)
    (i n : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (J : ComplexSourceFactor ε t d) :
    ComplexPhysicalBandSupported (primaryCompleteRowBand i)
      (primaryRowEndpointFactor ε ha t (primarySignedSteps (List.finRange d)) i n J).factor.value :=
  physicalSignedEndpoint_bandSupported ε a t _ (primaryCompleteOutputWeight_band i)

theorem primaryCompleteRowXEndpointFactor_band (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ)
    (i n : PrimarySlots (primarySignedSteps (List.finRange d)).length)
    (J : ComplexSourceFactor ε t d) :
    ComplexPhysicalBandSupported (primaryCompleteRowBand i)
      (primaryRowXEndpointFactor ε ha t (primarySignedSteps (List.finRange d)) i n J).factor.value :=
  physicalSignedXEndpoint_bandSupported ε a t _ (primaryCompleteOutputWeight_band i)

theorem primaryRowEndpointFactor_operator (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (qs : List (PrimaryAngularStep d))
    (i n : PrimarySlots qs.length) (J : ComplexSourceFactor ε t d)
    (q : BoundedSymbol (Point d)) (hq : ∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) :
    (primaryRowEndpointFactor ε ha t qs i n J).symbol.operator volume =
      (originalSignedProductSymbol ε ha ht 0 0).operator volume *
        (primaryOutputWeightSymbol qs i).operator volume *
          (primaryEntrySymbol qs i n).operator volume * q.operator volume := by
  simp_rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (primaryRowEndpointFactor ε ha t qs i n J).factor.value (physicalMomentum ξ) =
    (originalSignedProductSymbol ε ha ht 0 0).symbol ξ *
      (primaryOutputWeight qs i (physicalMomentum ξ) : ℂ) *
        (primarySplittingMatrix qs (physicalMomentum ξ) i n : ℂ) * q.symbol ξ
  rw [primaryRowEndpointFactor_value, physicalRootSymbol_physicalMomentum, hq,
    originalSignedProductSymbol_symbol]
  simp only [Nat.zero_add, pow_zero, pow_one, one_mul]

theorem primaryRowXEndpointFactor_operator (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (qs : List (PrimaryAngularStep d))
    (i n : PrimarySlots qs.length) (J : ComplexSourceFactor ε t d)
    (q : BoundedSymbol (Point d)) (hq : ∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) :
    (primaryRowXEndpointFactor ε ha t qs i n J).symbol.operator volume =
      (originalSignedProductSymbol ε ha ht 1 0).operator volume *
        (primaryOutputWeightSymbol qs i).operator volume *
          (primaryEntrySymbol qs i n).operator volume * q.operator volume := by
  simp_rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (primaryRowXEndpointFactor ε ha t qs i n J).factor.value (physicalMomentum ξ) =
    (originalSignedProductSymbol ε ha ht 1 0).symbol ξ *
      (primaryOutputWeight qs i (physicalMomentum ξ) : ℂ) *
        (primarySplittingMatrix qs (physicalMomentum ξ) i n : ℂ) * q.symbol ξ
  rw [primaryRowXEndpointFactor_value, primaryRowEndpointFactor_value,
    physicalRootSymbol_physicalMomentum, physicalXSymbol_physicalMomentum, hq,
    originalSignedProductSymbol_symbol]
  simp only [Nat.zero_add, pow_one, Complex.ofReal_mul]
  ring

end HighDimensionalNeumannPolya
