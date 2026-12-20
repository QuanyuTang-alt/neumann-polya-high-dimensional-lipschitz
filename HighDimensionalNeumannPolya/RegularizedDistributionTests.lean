module

public import HighDimensionalNeumannPolya.MomentLayerCake
public import HighDimensionalNeumannPolya.LocalizedTraceDistribution

/-! A common positive cutoff works simultaneously before and after
performing the two scalar integrations. -/

@[expose] public noncomputable section

open Set MeasureTheory

namespace HighDimensionalNeumannPolya

variable {q T u v l h a t : ℝ}

theorem momentFloor_pos (hq : 0 < q) : 0 < q^2/2 := by positivity

theorem momentFloor_le (hq : 0 < q) (hl : 1/2 ≤ l) (ht : q ≤ t) :
    q^2/2 ≤ l*t^2 := by
  rw [show q^2 / 2 = (1/2)*q^2 by ring]
  exact mul_le_mul hl (pow_le_pow_left₀ hq.le ht 2) (sq_nonneg _)
    (le_trans (by norm_num) hl)

namespace NormalizedDomain

variable (X : NormalizedDomain)

theorem regularizedDistribution_shifted (ha : 0 < a) (hq : 0 < q) (hT : q ≤ T)
    (hl : 1/2 ≤ l) (hh : 0 ≤ h) :
    (X.regularizedDistribution ha (momentFloor_pos hq)).eval (shiftedMoment q T l h) =
      X.regularized ha (shiftedMoment q T l h) := by
  have hl₀ : 0 < l := lt_of_lt_of_le (by norm_num) hl
  refine X.regularizedDistribution_eval ha _ (shiftedMoment_smooth hq hT hl₀ hh).continuous
    (fun y hy => shiftedMoment_zero hq hT hl₀ hh ?_)
  exact hy.trans_le (momentFloor_le hq hl (le_add_of_nonneg_right hh))

theorem regularizedDistribution_step (ha : 0 < a) (hq : 0 < q)
    (hu : 1/2 ≤ u) (huv : u < v) (ht : q ≤ t) :
    (X.regularizedDistribution ha (momentFloor_pos hq)).eval
        (rescaledRealTest (intervalStep u v) t) =
      X.regularized ha (rescaledRealTest (intervalStep u v) t) := by
  have ht₀ := hq.trans_le ht
  refine X.regularizedDistribution_eval ha _
    ((intervalStep_smooth u v).continuous.comp (continuous_id.div_const _)) ?_
  intro y hy
  exact intervalStep_zero huv ((div_le_iff₀ (sq_pos_of_pos ht₀)).mpr
    (hy.le.trans (momentFloor_le hq hu ht)))

end NormalizedDomain

end HighDimensionalNeumannPolya
