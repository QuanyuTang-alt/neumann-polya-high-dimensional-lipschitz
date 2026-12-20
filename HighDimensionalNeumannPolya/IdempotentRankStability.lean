module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.Complex.Basic

/-!
Idempotents at operator-norm distance less than one have isomorphic
finite-dimensional ranges. The proof uses the actual restriction
of either idempotent to the other range, without choosing bases.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

def idempotentRangeComparison (P Q : H →L[ℂ] H) : Q.range →L[ℂ] P.range :=
  (P.codRestrict P.range (fun v => ⟨v, rfl⟩)).domRestrict Q.range

theorem idempotentRangeComparison_injective (P Q : H →L[ℂ] H)
    (hQ : Q * Q = Q) (hnorm : ‖Q - P‖ < 1) :
    Function.Injective (idempotentRangeComparison P Q) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  have hPu : P (u : H) = 0 := congrArg (fun v : P.range => (v : H)) hu
  have hQu : Q (u : H) = u := by
    obtain ⟨v, hv⟩ := u.property
    change Q v = (u : H) at hv
    have h := congrArg (fun T : H →L[ℂ] H => T v) hQ
    change Q (Q v) = Q v at h
    rwa [hv] at h
  have he : (Q - P) (u : H) = u := by
    rw [sub_apply, hPu, sub_zero, hQu]
  by_contra hn
  have hpos : 0 < ‖(u : H)‖ := norm_pos_iff.mpr
    (fun h => hn (Subtype.ext h))
  have hb := (Q - P).le_opNorm (u : H)
  rw [he] at hb
  have hl : ‖Q - P‖ * ‖(u : H)‖ < ‖(u : H)‖ := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hnorm hpos
  exact (not_lt_of_ge hb) hl

theorem idempotent_finiteRange_stability (P Q : H →L[ℂ] H)
    [FiniteDimensional ℂ P.range]
    (hP : P * P = P) (hQ : Q * Q = Q) (hnorm : ‖Q - P‖ < 1) :
    FiniteDimensional ℂ Q.range ∧
      Module.finrank ℂ Q.range = Module.finrank ℂ P.range := by
  have hinj := idempotentRangeComparison_injective P Q hQ hnorm
  let : FiniteDimensional ℂ Q.range := FiniteDimensional.of_injective
    (idempotentRangeComparison P Q).toLinearMap hinj
  refine ⟨inferInstance, le_antisymm ?_ ?_⟩
  · exact LinearMap.finrank_le_finrank_of_injective
      (f := (idempotentRangeComparison P Q).toLinearMap) hinj
  · apply LinearMap.finrank_le_finrank_of_injective
      (f := (idempotentRangeComparison Q P).toLinearMap)
    apply idempotentRangeComparison_injective Q P hP
    rwa [norm_sub_rev]

end HighDimensionalNeumannPolya
