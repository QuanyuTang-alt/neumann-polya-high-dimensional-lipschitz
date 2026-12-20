module

public import HighDimensionalNeumannPolya.FiniteRankInverseReduction
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
A local finite determinant for a finite-rank perturbation. Its zeros
are exactly failures of invertibility of the original infinite-dimensional
operator, wherever the small remainder is invertible.
-/

@[expose] public noncomputable section

open scoped Topology BigOperators

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

def finiteCoordinateMatrix {n : ℕ} (S : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
    Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix' S.toLinearMap

theorem finiteCoordinateMatrix_apply {n : ℕ}
    (S : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (i j : Fin n) :
    finiteCoordinateMatrix S i j = S (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply S.toLinearMap i j

theorem finiteCoordinateMatrix_det_ne_zero_iff {n : ℕ}
    (S : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
    (finiteCoordinateMatrix S).det ≠ 0 ↔ IsUnit S := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    finiteCoordinateMatrix, LinearMap.isUnit_toMatrix'_iff,
    ← ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap]

theorem analyticAt_finiteCoordinateMatrix_det {n : ℕ}
    {S : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {z : ℂ}
    (hS : AnalyticAt ℂ S z) :
    AnalyticAt ℂ (fun w => (finiteCoordinateMatrix (S w)).det) z := by
  classical
  have he (i j : Fin n) :
      AnalyticAt ℂ (fun w => finiteCoordinateMatrix (S w) i j) z := by
    let e : ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.apply ℂ (Fin n → ℂ) (Pi.single j 1))
    have hh := (e.analyticAt (S z)).comp (f := S) hS
    simpa only [Function.comp_def, e, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply,
      finiteCoordinateMatrix_apply] using hh
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  exact Finset.analyticAt_fun_prod _ (fun i _ => he (σ i) i)

def finiteRankLocalDeterminant {n : ℕ} (A : H →L[ℂ] H)
    (U : (Fin n → ℂ) →L[ℂ] H) (V : H →L[ℂ] (Fin n → ℂ)) : ℂ :=
  (finiteCoordinateMatrix
    (1 - V.comp ((Ring.inverse (1 - (A - U.comp V))).comp U))).det

omit [CompleteSpace H] in
theorem finiteRankLocalDeterminant_ne_zero_iff {n : ℕ} (A : H →L[ℂ] H)
    (U : (Fin n → ℂ) →L[ℂ] H) (V : H →L[ℂ] (Fin n → ℂ))
    (hR : IsUnit (1 - (A - U.comp V))) :
    finiteRankLocalDeterminant A U V ≠ 0 ↔ IsUnit (1 - A) := by
  rw [finiteRankLocalDeterminant, finiteCoordinateMatrix_det_ne_zero_iff]
  exact (finiteRankPerturbation_isUnit_iff A U V hR).symm

theorem analyticAt_finiteRankLocalDeterminant {n : ℕ}
    {A : ℂ → H →L[ℂ] H} {z : ℂ} (hA : AnalyticAt ℂ A z)
    (U : (Fin n → ℂ) →L[ℂ] H) (V : H →L[ℂ] (Fin n → ℂ))
    (hR : IsUnit (1 - (A z - U.comp V))) :
    AnalyticAt ℂ (fun w => finiteRankLocalDeterminant (A w) U V) z := by
  have hi := analyticAt_finiteRankPerturbation_inverse hA U V hR
  let e : (H →L[ℂ] H) →L[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    (ContinuousLinearMap.compL ℂ (Fin n → ℂ) H (Fin n → ℂ) V).comp
      ((ContinuousLinearMap.compL ℂ (Fin n → ℂ) H H).flip U)
  have he := (e.analyticAt (Ring.inverse (1 - (A z - U.comp V)))).comp
    (f := fun w => Ring.inverse (1 - (A w - U.comp V))) hi
  have he' : AnalyticAt ℂ (fun w =>
      V.comp ((Ring.inverse (1 - (A w - U.comp V))).comp U)) z := by
    simpa only [Function.comp_def, e, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply] using
      he
  have hS : AnalyticAt ℂ (fun w =>
      1 - V.comp ((Ring.inverse (1 - (A w - U.comp V))).comp U)) z :=
    analyticAt_const.sub he'
  exact analyticAt_finiteCoordinateMatrix_det hS

end HighDimensionalNeumannPolya
