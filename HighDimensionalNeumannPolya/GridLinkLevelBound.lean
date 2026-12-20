module

public import HighDimensionalNeumannPolya.GridLinkCharge
public import HighDimensionalNeumannPolya.GridCutoffBalance

/-! One full angular/radial level, summed over all parameter cubes
and both endpoint partitions. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped Classical InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {d : ℕ} {ι ι' K J : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

namespace FreePacket
variable (D : FreePacket d ι K) (E : FreePacket d ι' J) (s : ParameterSlice d 24)
  (S : Finset ι) (T : Finset ι') (e : GridLevel)

omit [CompleteSpace K] [CompleteSpace J] [NormedAddCommGroup K] [NormedAddCommGroup J] [InnerProductSpace ℂ K] [InnerProductSpace ℂ J] in
theorem grid_link_signs {a i j : NoiseIndex} (hp : e.picks a i j) :
    s.CellSigns (D.block (frequencyCell (D.projected s) S e.left i))
      (E.block (frequencyCell (E.projected s) T e.right j))
        (gridCenter e.level a) e.width := by
  have hc : gridCenter e.level a =
      ownDyadicGridCenter gridStep e.level (gridCenter e.level a) :=
    congrArg (gridCenter e.level) (gridOwner_center e.level a).symm
  rw [hc]
  unfold GridLevel.picks at hp
  apply hp.cellSigns s _ _ gridStep_pos gridStep_le gridStep_small
  · intro w
    exact (Finset.mem_filter.mp w.prop).2.trans (gridOwner_center e.left i).symm
  · intro w
    exact (Finset.mem_filter.mp w.prop).2.trans (gridOwner_center e.right j).symm

variable [FiniteDimensional ℂ K] [FiniteDimensional ℂ J] {U : J →L[ℂ] K}
    {b L g : ℝ}

theorem grid_charge_split (hu : ‖U‖ ≤ 1) (hb : 0 < b) :
    (∫ x, D.levelCharge E s U S T e x ∂s.law) ≤
      s.rowFactor * b⁻¹ * e.scale^2 *
        (∑ a ∈ activeParameterGrid e.level, gridMass e.level a *
          e.rectangleSum a (D.projected s) (E.projected s) S T (fun I J' => D.mass I + E.mass J')) +
      s.pairFactor * b^4 * e.scale⁻¹^20 *
        (∑ a ∈ activeParameterGrid e.level, gridMass e.level a *
          e.rectangleSum a (D.projected s) (E.projected s) S T (D.linkMass E U)) := by
  rw [levelCharge_integral, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← GridLevel.rectangleSum_mul, ← GridLevel.rectangleSum_mul, ← GridLevel.rectangleSum_mul,
    ← GridLevel.rectangleSum_mul, ← GridLevel.rectangleSum_add]
  apply e.rectangleSum_mono
  intro i _ j _ hp
  have hb' := mul_pos hb (pow_pos (inv_pos.mpr e.scale_pos) 4)
  have hs := D.grid_link_signs E s S T e hp
  exact (D.link_cell_bound E s hu _ _ _ _ hs hb').trans_eq
    (s.balance_cell_cost e.scale_pos hb _ _ _)

theorem grid_charge_bound (hu : ‖U‖ ≤ 1) (hb : 0 < b) (hL : 4 ≤ L)
    (hy : ∀ i ∈ S, ‖D.projected s i‖ + 7 ≤ L)
    (hz : ∀ j ∈ T, ‖E.projected s j‖ + 7 ≤ L)
    (k : Fin 24) (hg : 0 < g)
    (hgap : ∀ i j, ⟪D.F i,U (E.F j)⟫_ℂ ≠ 0 →
      g ≤ |(D.projected s i - E.projected s j) k|) :
    (∫ x, D.levelCharge E s U S T e x ∂s.law) ≤
      e.scale * s.comparisonCost b L g (D.mass S + E.mass T) (D.linkMass E U S T) := by
  have hr := e.weighted_row_mass hL hy hz (fun i => ‖D.F i‖^2) (fun j => ‖E.F j‖^2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have hl := e.weighted_link_mass hL hy hz k hg (fun i j => ‖⟪D.F i,U (E.F j)⟫_ℂ‖^2)
    (fun _ _ => sq_nonneg _)
    (fun i _ j _ hij => hgap i j (by intro h; apply hij; simp [h]))
  have h₁ := s.rowFactor_pos
  have h₂ := s.pairFactor_pos
  have h₃ := e.scale_pos
  refine (D.grid_charge_split E s S T e hu hb).trans ?_
  apply le_trans _ (s.balance_grid_cost e (X := D.mass S + E.mass T)
    hb hL hg (D.linkMass_nonneg E U S T))
  exact add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
    (mul_le_mul_of_nonneg_left hl (by positivity))

end FreePacket
end HighDimensionalNeumannPolya
