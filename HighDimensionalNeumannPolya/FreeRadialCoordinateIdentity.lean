module

public import HighDimensionalNeumannPolya.FreeCoordinateIntegrationByParts
public import HighDimensionalNeumannPolya.SourceRadialCoordinateIdentity

/-!
The matching radial integration by parts formula for actual free
Lebesgue integrals. Subtracting it from the literal source trace gives
the relative radial identity; damped kernels have free coefficient zero.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BigOperators ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def scalarRadialWord (v : ℝ) (as : List SourceRadialLetter) (ξ : Point d) : ℂ :=
  (as.map (fun a => (a.weight.symbol v).symbol ξ)).prod

def scalarRadialShiftVariation (v : ℝ) :
    List SourceRadialLetter → Point d → ℂ
  | [], _ => 0
  | a :: as, ξ => (a.weight.derivative.symbol v).symbol ξ * scalarRadialWord v as ξ +
      (a.weight.symbol v).symbol ξ * scalarRadialShiftVariation v as ξ

theorem scalarMomentumWord_ofRadial (v : ℝ) (as : List SourceRadialLetter) (ξ : Point d) :
    scalarMomentumWord (as.map (fun a => CompactMomentumWeight.ofRadial a.weight v)) ξ =
      scalarRadialWord v as ξ := by
  unfold scalarMomentumWord scalarRadialWord
  simp only [List.map_map, Function.comp_def]
  rfl

theorem scalarMomentumWordVariation_ofRadial (v : ℝ) (as : List SourceRadialLetter)
    (j : Fin d) (ξ : Point d) :
    scalarMomentumWordVariation (physicalCoordinateDirection j)
      (as.map (fun a => CompactMomentumWeight.ofRadial a.weight v)) ξ =
      (-2 : ℂ) * (physicalMomentum ξ j : ℂ) * scalarRadialShiftVariation v as ξ := by
  induction as with
  | nil => simp only [List.map_nil, scalarMomentumWordVariation, scalarRadialShiftVariation, mul_zero]
  | cons a as ih =>
    change ((CompactMomentumWeight.ofRadial a.weight v).directionalSymbol
        (physicalCoordinateDirection j)).symbol ξ *
        scalarMomentumWord (as.map (fun a => CompactMomentumWeight.ofRadial a.weight v)) ξ +
      (a.weight.symbol v).symbol ξ * scalarMomentumWordVariation (physicalCoordinateDirection j)
        (as.map (fun a => CompactMomentumWeight.ofRadial a.weight v)) ξ = _
    rw [CompactRadialProfile.ofRadial_directionalSymbol_eq,
      physicalMomentum_coordinateDirection_vector, scalarMomentumWord_ofRadial, ih]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul, Complex.ofReal_mul,
      show (↑(-2 : ℝ) : ℂ) = (-2 : ℂ) by norm_num]
    change _ = (-2 : ℂ) * (physicalMomentum ξ j : ℂ) *
      ((a.weight.derivative.symbol v).symbol ξ * scalarRadialWord v as ξ +
        (a.weight.symbol v).symbol ξ * scalarRadialShiftVariation v as ξ)
    ring

theorem scalarRadialWord_smooth (v : ℝ) (as : List SourceRadialLetter) :
    ContDiff ℝ ∞ (scalarRadialWord (d := d) v as) := by
  have h := scalarMomentumWord_smooth
    (as.map (fun a => CompactMomentumWeight.ofRadial (d := d) a.weight v))
  simpa only [funext (scalarMomentumWord_ofRadial v as)] using h

def scalarRadialDerivativeWeight (v : ℝ) (as : List SourceRadialLetter) :
    CompactMomentumWeight d where
  function := scalarRadialShiftVariation v as
  smooth := by
    induction as with
    | nil => exact contDiff_const
    | cons a as ih =>
      exact ((a.weight.derivative.momentumFunction_smooth v).mul
        (scalarRadialWord_smooth v as)).add ((a.weight.momentumFunction_smooth v).mul ih)
  compact := by
    induction as with
    | nil => exact HasCompactSupport.zero
    | cons a as ih =>
      exact ((a.weight.derivative.momentumFunction_compact v).mul_right).add ih.mul_left

def freeRadialDotCoordinate (v : ℝ) (as : List SourceRadialLetter) (j : Fin d)
    (ξ : Point d) : ℂ :=
  (physicalMomentum ξ j : ℂ) *
    ((physicalMomentum ξ j : ℂ) * scalarRadialShiftVariation v as ξ)

theorem freeRadialDotCoordinate_integrable (v : ℝ) (as : List SourceRadialLetter) (j : Fin d) :
    Integrable (freeRadialDotCoordinate v as j) volume :=
  (((scalarRadialDerivativeWeight (d := d) v as).coordinate j).coordinate j).integrable

theorem freeRadial_coordinate_integrationByParts (v : ℝ) (as : List SourceRadialLetter)
    (hne : as ≠ []) (j : Fin d) :
    (∫ ξ : Point d, scalarRadialWord v as ξ) =
      2 * ∫ ξ : Point d, freeRadialDotCoordinate v as j ξ := by
  have hn : as.map (fun a => CompactMomentumWeight.ofRadial (d := d) a.weight v) ≠ [] := by
    intro h
    exact hne (List.eq_nil_of_map_eq_nil h)
  have h := freeMomentumWord_coordinate_integrationByParts
    (as.map (fun a => CompactMomentumWeight.ofRadial (d := d) a.weight v)) hn
    j (physicalCoordinateDirection j)
  simp only [physicalMomentum_coordinateDirection, Complex.ofReal_one, one_mul,
    scalarMomentumWord_ofRadial, scalarMomentumWordVariation_ofRadial] at h
  have he (ξ : Point d) : (physicalMomentum ξ j : ℂ) *
      ((-2 : ℂ) * (physicalMomentum ξ j : ℂ) * scalarRadialShiftVariation v as ξ) =
      (-2 : ℂ) * freeRadialDotCoordinate v as j ξ := by
    unfold freeRadialDotCoordinate
    ring
  simp_rw [he] at h
  rw [integral_const_mul] at h
  linear_combination h

theorem freeRadial_dimension_integrationByParts (v : ℝ) (as : List SourceRadialLetter)
    (hne : as ≠ []) :
    (d : ℂ) * (∫ ξ : Point d, scalarRadialWord v as ξ) =
      2 * ∑ j : Fin d, ∫ ξ : Point d, freeRadialDotCoordinate v as j ξ := by
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl
    (fun j _ => freeRadial_coordinate_integrationByParts v as hne j)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum] using hs

def RadialKernelKind.freeScalar : RadialKernelKind → ℂ
  | .position => 1
  | .damped => 0

def sourceRadialFreeCoefficient (Ω : Opens (Point d)) (as : List SourceRadialLetter) : ℂ :=
  (domainVolume (Ω : Set (Point d)) : ℂ) * (as.map (fun a => a.kind.freeScalar)).prod

def sourceRadialFreeTrace (Ω : Opens (Point d)) (v : ℝ)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) : ℂ :=
  sourceRadialFreeCoefficient Ω (a :: as) * ∫ ξ : Point d, scalarRadialWord v (a :: as) ξ

def sourceRadialFreeDotTrace (Ω : Opens (Point d)) (v : ℝ)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) (j : Fin d) : ℂ :=
  sourceRadialFreeCoefficient Ω (a :: as) * ∫ ξ : Point d, freeRadialDotCoordinate v (a :: as) j ξ

theorem sourceRadialFreeTrace_dimension_integrationByParts (Ω : Opens (Point d)) (v : ℝ)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    (d : ℂ) * sourceRadialFreeTrace Ω v a as =
      2 * ∑ j : Fin d, sourceRadialFreeDotTrace Ω v a as j := by
  have h := freeRadial_dimension_integrationByParts (d := d) v (a :: as) (List.cons_ne_nil _ _)
  unfold sourceRadialFreeTrace sourceRadialFreeDotTrace
  rw [← Finset.mul_sum]
  calc
    _ = sourceRadialFreeCoefficient Ω (a :: as) *
        ((d : ℂ) * ∫ ξ : Point d, scalarRadialWord v (a :: as) ξ) := by ring
    _ = _ := by rw [h]; ring

def sourceRadialRelativeTrace (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a b : SourceRadialLetter) (as : List SourceRadialLetter) : ℂ :=
  operatorTrace (sourceRadialWordOperator Ω v τ hτ (a :: b :: as)) -
    sourceRadialFreeTrace Ω v a (b :: as)

def sourceRadialRelativeDotTrace (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a b : SourceRadialLetter)
    (as : List SourceRadialLetter) (j : Fin d) : ℂ :=
  operatorTrace (sourceRadialDotCoordinate Ω v τ hτ a (b :: as) j) -
    sourceRadialFreeDotTrace Ω v a (b :: as) j

theorem sourceRadialRelative_dimension_integrationByParts (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (a b : SourceRadialLetter) (as : List SourceRadialLetter) :
    (d : ℂ) * sourceRadialRelativeTrace Ω v τ hτ a b as =
      2 * ∑ j : Fin d, sourceRadialRelativeDotTrace Ω v τ hτ a b as j := by
  unfold sourceRadialRelativeTrace sourceRadialRelativeDotTrace
  rw [mul_sub, Finset.sum_sub_distrib, mul_sub,
    sourceRadial_dimension_integrationByParts Ω hfinite v hτ a b as,
    sourceRadialFreeTrace_dimension_integrationByParts]

end HighDimensionalNeumannPolya
