module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic

/-!
Invertibility of a finite-rank perturbation reduces to invertibility on
the finite coordinate space. The two inverse identities are proved for
continuous linear maps between different Banach spaces.
-/

@[expose] public noncomputable section

open scoped Topology

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

theorem one_sub_comp_isUnit_of_reverse (U : K →L[ℂ] H) (V : H →L[ℂ] K)
    (h : IsUnit (1 - V.comp U)) : IsUnit (1 - U.comp V) := by
  let S := Ring.inverse (1 - V.comp U)
  have hleft : S * (1 - V.comp U) = 1 := Ring.inverse_mul_cancel _ h
  have hright : (1 - V.comp U) * S = 1 := Ring.mul_inverse_cancel _ h
  refine ⟨⟨1 - U.comp V, 1 + U.comp (S.comp V), ?_, ?_⟩, rfl⟩
  · ext x
    have hs := congrArg (fun T : K →L[ℂ] K => U (T (V x))) hright
    simp only [mul_apply_eq_comp, sub_apply,
      one_apply_eq_self, ContinuousLinearMap.comp_apply,
      map_sub] at hs
    simp only [mul_apply_eq_comp, sub_apply,
      add_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, map_add]
    calc
      _ = x + (U (S (V x)) - U (V (U (S (V x)))) - U (V x)) := by abel
      _ = x := by rw [hs]; abel
  · ext x
    have hs := congrArg (fun T : K →L[ℂ] K => U (T (V x))) hleft
    simp only [mul_apply_eq_comp, sub_apply,
      one_apply_eq_self, ContinuousLinearMap.comp_apply,
      map_sub] at hs
    simp only [mul_apply_eq_comp, sub_apply,
      add_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, map_sub]
    calc
      _ = x - U (V x) + (U (S (V x)) - U (S (V (U (V x))))) := by abel
      _ = x - U (V x) + U (V x) := by rw [hs]
      _ = x := by abel

theorem one_sub_comp_isUnit_iff (U : K →L[ℂ] H) (V : H →L[ℂ] K) :
    IsUnit (1 - U.comp V) ↔ IsUnit (1 - V.comp U) :=
  ⟨one_sub_comp_isUnit_of_reverse V U, one_sub_comp_isUnit_of_reverse U V⟩

theorem finiteRankPerturbation_factor (A : H →L[ℂ] H)
    (U : K →L[ℂ] H) (V : H →L[ℂ] K)
    (hR : IsUnit (1 - (A - U.comp V))) :
    1 - A = (1 - (A - U.comp V)) *
      (1 - (Ring.inverse (1 - (A - U.comp V))).comp (U.comp V)) := by
  change 1 - A = (1 - (A - U.comp V)) *
    (1 - Ring.inverse (1 - (A - U.comp V)) * U.comp V)
  rw [mul_sub, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ hR, one_mul]
  abel

theorem finiteRankPerturbation_isUnit_iff (A : H →L[ℂ] H)
    (U : K →L[ℂ] H) (V : H →L[ℂ] K)
    (hR : IsUnit (1 - (A - U.comp V))) :
    IsUnit (1 - A) ↔
      IsUnit (1 - V.comp ((Ring.inverse (1 - (A - U.comp V))).comp U)) := by
  rw [finiteRankPerturbation_factor A U V hR]
  conv_lhs => arg 1; lhs; rw [← hR.unit_spec]
  rw [Units.isUnit_units_mul, ← ContinuousLinearMap.comp_assoc]
  exact one_sub_comp_isUnit_iff _ V

variable [CompleteSpace H]

theorem finiteRankPerturbation_remainder_unit (A : H →L[ℂ] H)
    (U : K →L[ℂ] H) (V : H →L[ℂ] K) (hsmall : ‖A - U.comp V‖ < 1) :
    IsUnit (1 - (A - U.comp V)) :=
  isUnit_one_sub_of_norm_lt_one hsmall

theorem analyticAt_finiteRankPerturbation_inverse
    {A : ℂ → H →L[ℂ] H} {z : ℂ} (hA : AnalyticAt ℂ A z)
    (U : K →L[ℂ] H) (V : H →L[ℂ] K)
    (hR : IsUnit (1 - (A z - U.comp V))) :
    AnalyticAt ℂ (fun w => Ring.inverse (1 - (A w - U.comp V))) z := by
  have hi : AnalyticAt ℂ Ring.inverse (1 - (A z - U.comp V)) :=
    analyticAt_inverse (𝕜 := ℂ) hR.unit
  have hf : AnalyticAt ℂ (fun w : ℂ => 1 - (A w - U.comp V)) z :=
    (analyticAt_const.sub (hA.sub analyticAt_const))
  exact hi.comp (f := fun w : ℂ => 1 - (A w - U.comp V)) hf

end HighDimensionalNeumannPolya
