module

public import HighDimensionalNeumannPolya.SharpNormalization
public import HighDimensionalNeumannPolya.SharpRadialMoment
public import HighDimensionalNeumannPolya.WholeSpaceHeat

/-! Identification of the relative mass and the exact dimensional factor. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

theorem varianceFactor_pos {p : ℝ} (hp : 0 < p) : 0 < varianceFactor p := by
  unfold varianceFactor
  positivity

theorem varianceFactor_bounds {p : ℝ} (hp : 0 < p) :
    2 - 6 / p ≤ varianceFactor p ∧ varianceFactor p < 2 := by
  unfold varianceFactor
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem tendsto_varianceFactor : Tendsto varianceFactor atTop (𝓝 2) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).sub
    (tendsto_const_nhds (x := (6 : ℝ)) |>.div_atTop tendsto_id)
  simp only [sub_zero, id_eq] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp => (varianceFactor_bounds hp).1)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp => (varianceFactor_bounds hp).2.le)

namespace NormalizedDomain
variable (X : NormalizedDomain)

theorem W_eq : X.W = X.Ω.vol * weyl X.d 1 X.p := by
  rw [W, X.Ω.W_eq_weyl X.p_pos]
  unfold weyl
  ring

theorem heatTime_eq : heatTime X.d X.p X.p_pos = 1 / 4 := by
  have hd : 0 < (X.d : ℝ) := by exact_mod_cast X.dim_pos
  apply NNReal.eq
  change (X.d : ℝ) / (8 * X.p) = ((1/4:ℝ≥0):ℝ)
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, p]
  field_simp
  ring

theorem alpha_eq : X.alpha = normalizedHeatLoss X.Ω.domain X.Ω.volume_lt_top (1 / 4) := by
  rw [← X.heatTime_eq, normalizedHeatLoss_eq_heatLoss _ _ X.Ω.volume_pos]
  rfl

theorem B_eq : X.B = relativeHeatMass X.Ω.domain X.Ω.volume_lt_top := by
  rw [B, X.W_eq, X.alpha_eq]
  rfl

theorem tendsto_p {ι : Type*} {l : Filter ι} {Y : ι → NormalizedDomain}
    (hd : Tendsto (fun i => (Y i).d) l atTop) :
    Tendsto (fun i => (Y i).p) l atTop :=
  (tendsto_natCast_atTop_atTop.comp hd).atTop_div_const (by norm_num : (0 : ℝ) < 2)

end NormalizedDomain

end HighDimensionalNeumannPolya
