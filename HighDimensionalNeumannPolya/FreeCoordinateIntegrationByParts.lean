module

public import HighDimensionalNeumannPolya.CompactMomentumWeights
public import HighDimensionalNeumannPolya.PhysicalRadialDifferentiation
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
Integration by parts for genuine free momentum integrals. The free
term is a Lebesgue integral, never the trace of a whole-space
multiplication operator.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

namespace CompactMomentumWeight

theorem integrable (u : CompactMomentumWeight d) : Integrable u.function volume :=
  u.smooth.continuous.integrable_of_hasCompactSupport u.compact

theorem integral_directional_zero (u : CompactMomentumWeight d) (e : Point d) :
    (∫ ξ : Point d, fderiv ℝ u.function ξ e) = 0 := by
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := (volume : Measure (Point d))) (f := fun _ => (1 : ℝ)) (g := u.function) (v := e)
    (by
      simp only [fderiv_const_apply, zero_apply, zero_smul]
      exact integrable_zero (Point d) ℂ volume)
    (by simpa only [one_smul, directional] using (u.directional e).integrable)
    (by simpa only [one_smul] using u.integrable)
    (fun ξ _ => differentiableAt_const _)
    (fun ξ _ => u.smooth.differentiable (by simp) ξ)
  simpa only [one_smul, fderiv_const_apply, zero_apply, zero_smul, integral_zero, neg_zero] using h

theorem coordinate_integrationByParts (u : CompactMomentumWeight d)
    (j : Fin d) (e : Point d) :
    (physicalMomentum e j : ℂ) * (∫ ξ : Point d, u.function ξ) +
      (∫ ξ : Point d, (physicalMomentum ξ j : ℂ) * fderiv ℝ u.function ξ e) = 0 := by
  have h := (u.coordinate j).integral_directional_zero e
  have he : (fun ξ : Point d => fderiv ℝ (u.coordinate j).function ξ e) =
      (fun ξ => (physicalMomentum e j : ℂ) * u.function ξ +
        (physicalMomentum ξ j : ℂ) * fderiv ℝ u.function ξ e) := by
    funext ξ
    exact u.coordinate_directional j ξ e
  have hi : Integrable (fun ξ : Point d =>
      (physicalMomentum ξ j : ℂ) * fderiv ℝ u.function ξ e) volume :=
    ((u.directional e).coordinate j).integrable
  rw [he, integral_add (u.integrable.const_mul _) hi, integral_const_mul] at h
  exact h

end CompactMomentumWeight

def scalarMomentumWord (as : List (CompactMomentumWeight d)) (ξ : Point d) : ℂ :=
  (as.map (fun u => u.function ξ)).prod

def scalarMomentumWordVariation (e : Point d) :
    List (CompactMomentumWeight d) → Point d → ℂ
  | [], _ => 0
  | a :: as, ξ => fderiv ℝ a.function ξ e * scalarMomentumWord as ξ +
      a.function ξ * scalarMomentumWordVariation e as ξ

theorem scalarMomentumWord_smooth (as : List (CompactMomentumWeight d)) :
    ContDiff ℝ ∞ (scalarMomentumWord as) := by
  induction as with
  | nil => exact contDiff_const
  | cons a as ih => exact a.smooth.mul ih

def compactMomentumProduct (as : List (CompactMomentumWeight d)) (hne : as ≠ []) :
    CompactMomentumWeight d where
  function := scalarMomentumWord as
  smooth := scalarMomentumWord_smooth as
  compact := by
    cases as with
    | nil => exact (hne rfl).elim
    | cons a as => exact a.compact.mul_right

theorem scalarMomentumWord_directional (as : List (CompactMomentumWeight d))
    (ξ e : Point d) :
    fderiv ℝ (scalarMomentumWord as) ξ e = scalarMomentumWordVariation e as ξ := by
  induction as with
  | nil =>
    change fderiv ℝ (fun _ : Point d => (1 : ℂ)) ξ e = 0
    rw [fderiv_const_apply, zero_apply]
  | cons a as ih =>
    have h := (a.smooth.differentiable (by simp) ξ).hasFDerivAt.mul
      ((scalarMomentumWord_smooth as).differentiable (by simp) ξ).hasFDerivAt
    change HasFDerivAt (scalarMomentumWord (a :: as)) _ ξ at h
    rw [h.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ih, scalarMomentumWordVariation]
    ring

theorem freeMomentumWord_coordinate_integrationByParts
    (as : List (CompactMomentumWeight d)) (hne : as ≠ []) (j : Fin d) (e : Point d) :
    (physicalMomentum e j : ℂ) * (∫ ξ : Point d, scalarMomentumWord as ξ) +
      (∫ ξ : Point d, (physicalMomentum ξ j : ℂ) * scalarMomentumWordVariation e as ξ) = 0 := by
  have h := (compactMomentumProduct as hne).coordinate_integrationByParts j e
  change (physicalMomentum e j : ℂ) * (∫ ξ : Point d, scalarMomentumWord as ξ) +
    (∫ ξ : Point d, (physicalMomentum ξ j : ℂ) * fderiv ℝ (scalarMomentumWord as) ξ e) = 0 at h
  simpa only [scalarMomentumWord_directional] using h

theorem freeMomentumWord_dimension_integrationByParts
    (as : List (CompactMomentumWeight d)) (hne : as ≠ []) :
    (d : ℂ) * (∫ ξ : Point d, scalarMomentumWord as ξ) +
      ∑ j : Fin d, (∫ ξ : Point d, (physicalMomentum ξ j : ℂ) *
        scalarMomentumWordVariation (physicalCoordinateDirection j) as ξ) = 0 := by
  have hj (j : Fin d) := freeMomentumWord_coordinate_integrationByParts
    as hne j (physicalCoordinateDirection j)
  simp only [physicalMomentum_coordinateDirection, Complex.ofReal_one, one_mul] at hj
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl (fun j _ => hj j)
  rw [Finset.sum_add_distrib] at hs
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_zero] using hs

end HighDimensionalNeumannPolya
