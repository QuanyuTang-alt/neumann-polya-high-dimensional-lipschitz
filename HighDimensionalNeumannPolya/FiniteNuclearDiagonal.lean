module

public import HighDimensionalNeumannPolya.SchattenOne
public import HighDimensionalNeumannPolya.FiniteNuclearTrace

/-!
The sum of the absolute values of a finite orthonormal diagonal is
bounded by the nuclear norm. This applies to arbitrary operators.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype κ]

theorem NuclearSeries.sum_norm_diagonal_le_cost (s : NuclearSeries ι H H)
    (e : κ → H) (he : Orthonormal ℂ e) :
    (∑ j, ‖⟪e j, s.operator (e j)⟫_ℂ‖) ≤ s.cost := by
  let f : κ → ι → ℂ := fun j i => ⟪s.source i, e j⟫_ℂ * ⟪e j, s.target i⟫_ℂ
  have hs (j : κ) : Summable (fun i => ‖f j i‖) := by
    apply s.summable_cost.of_norm_bounded
    intro i
    change ‖‖f j i‖‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hb := orthonormal_sum_norm_inner_mul_inner_le e he
      (s.target i) (s.source i) {j}
    simpa only [Finset.sum_singleton, f, mul_comm] using hb
  have hd (j : κ) :
      ⟪e j, s.operator (e j)⟫_ℂ = ∑' i, f j i := by
    have h := ((innerSL ℂ (e j)).comp
      (ContinuousLinearMap.apply ℂ H (e j))).map_tsum s.summable_operators
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
      NuclearSeries.operator, f] using h
  calc
    _ ≤ ∑ j, ∑' i, ‖f j i‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [hd j]
      exact norm_tsum_le_tsum_norm (hs j)
    _ = ∑' i, ∑ j, ‖f j i‖ := (Summable.tsum_finsetSum (fun j _ => hs j)).symm
    _ ≤ s.cost := by
      have hb (i : ι) : (∑ j, ‖f j i‖) ≤ ‖s.target i‖ * ‖s.source i‖ :=
        (orthonormal_sum_norm_inner_mul_inner_le e he
          (s.target i) (s.source i) Finset.univ).trans_eq (mul_comm _ _)
      exact (Summable.of_nonneg_of_le
        (fun i => Finset.sum_nonneg fun j _ => norm_nonneg _) hb s.summable_cost).tsum_le_tsum
          hb s.summable_cost

theorem ofReal_sum_norm_orthonormal_diagonal_le_nuclearNorm
    (A : H →L[ℂ] H) (e : κ → H) (he : Orthonormal ℂ e) :
    ENNReal.ofReal (∑ j, ‖⟪e j, A (e j)⟫_ℂ‖) ≤ nuclearNorm A := by
  apply le_iInf
  intro s
  simpa only [s.property] using
    ENNReal.ofReal_le_ofReal (s.val.sum_norm_diagonal_le_cost e he)

theorem sum_norm_orthonormal_diagonal_le_traceNorm
    (A : H →L[ℂ] H) (hA : IsTraceClass A) (e : κ → H) (he : Orthonormal ℂ e) :
    (∑ j, ‖⟪e j, A (e j)⟫_ℂ‖) ≤ traceNorm A := by
  have h := ENNReal.toReal_mono hA.nuclearNorm_lt_top.ne
    (ofReal_sum_norm_orthonormal_diagonal_le_nuclearNorm A e he)
  simpa only [traceNorm, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun j _ => norm_nonneg _)] using h

end HighDimensionalNeumannPolya
