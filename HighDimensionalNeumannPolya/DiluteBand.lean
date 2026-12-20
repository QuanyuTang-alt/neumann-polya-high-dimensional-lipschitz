module

public import HighDimensionalNeumannPolya.TrialBand
public import HighDimensionalNeumannPolya.FrozenClassical
public import HighDimensionalNeumannPolya.SharpOverlapGain

/-! A unit band strictly below the free energy. The lower bound
only needs to be positive and independent of dimension. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {D : ℝ}

def innerBall (d : ℕ) (D : ℝ) : Set (Point d) := {ξ | D < shellX d 0 ξ}

def diluteBand (d : ℕ) (D : ℝ) := innerBall d D \ innerBall d (D+1)

theorem mem_diluteBand {ξ : Point d} :
    ξ ∈ diluteBand d D ↔ D < shellX d 0 ξ ∧ shellX d 0 ξ ≤ D+1 := by
  simp [diluteBand,innerBall]

theorem measurableSet_innerBall (d : ℕ) (D : ℝ) : MeasurableSet (innerBall d D) :=
  (isOpen_lt continuous_const (continuous_shellX d 0)).measurableSet

theorem measurableSet_diluteBand (d : ℕ) (D : ℝ) : MeasurableSet (diluteBand d D) :=
  (measurableSet_innerBall d D).diff (measurableSet_innerBall d _)

theorem innerBall_subset (hD : 0 ≤ D) : innerBall d D ⊆ trialBand 0 0 := by
  intro ξ hξ
  change D < shellX d 0 ξ at hξ
  rw [trialBand_iff,frozenXSymbol]
  unfold shellX at hξ
  linarith only [hξ,hD,regularization_nonneg 0 ξ]

theorem innerBall_finite (hD : 0 ≤ D) : volume (innerBall d D) < ∞ :=
  (measure_mono (innerBall_subset hD)).trans_lt (trialBand_compact _ _).measure_lt_top

theorem diluteBand_finite (hD : 0 ≤ D) : volume (diluteBand d D) < ∞ :=
  (measure_mono sdiff_subset).trans_lt (innerBall_finite hD)

theorem innerBall_volume (hd : 0 < d) (hp : D < (d:ℝ)/2) :
    volume.real (innerBall d D) = weyl d 1 ((d:ℝ)/2 - D) := by
  have he : innerBall d D = Metric.ball (classicalBallCenter (0:Point d))
      (classicalBallRadius ((d:ℝ)/2 - D)) := by
    ext ξ
    rw [← classicalBall_iff (sub_pos.mpr hp),add_zero]
    change D < shellX d 0 ξ ↔ _
    unfold shellX
    constructor <;> intro h <;> linarith
  rw [he,volume_classicalBall hd (sub_pos.mpr hp),weyl,mul_one]

theorem weyl_ratio {E G : ℝ} (hE : 0 < E) (hG : 0 ≤ G) :
    weyl d 1 G = (G/E) ^ ((d:ℝ)/2) * weyl d 1 E := by
  unfold weyl
  rw [show G / (4*Real.pi^2) = G/E * (E / (4*Real.pi^2)) by field_simp,
    Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem innerBall_lower (hd : 0 < d) (hD : 0 ≤ D) (hp : 2*D < (d:ℝ)/2) :
    Real.exp (-2*D) * unitWeyl d ≤ volume.real (innerBall d D) := by
  let p := (d:ℝ)/2
  have hp₀ : 0 < p := by unfold p; positivity
  have hp₁ : D < p := by unfold p; linarith
  have ht := sub_pos.mpr hp₁
  rw [innerBall_volume hd hp₁,weyl_ratio hp₀ ht.le]
  refine mul_le_mul_of_nonneg_right ?_ (unitWeyl_pos hd).le
  have hb : Real.exp (-2*D / p) ≤ (p-D) / p := by
    rw [show -2*D / p = -(2*D / p) by ring,Real.exp_neg,inv_le_comm₀ (by positivity)
      (by positivity),inv_div]
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_le_iff₀ ht]
    field_simp
    change 2*D < p at hp
    nlinarith only [mul_nonneg hD (sub_nonneg.mpr hp.le)]
  have hh := Real.rpow_le_rpow (Real.exp_pos _).le hb hp₀.le
  rwa [← Real.exp_mul,div_mul_cancel₀ _ hp₀.ne'] at hh

def diluteFraction (D : ℝ) := (1 - Real.exp (-1)) * Real.exp (-2*D)

theorem diluteFraction_pos (D : ℝ) : 0 < diluteFraction D :=
  mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) (Real.exp_pos _)

theorem diluteBand_lower (hd : 0 < d) (hD : 1 ≤ D) (hp : 2*D < (d:ℝ)/2) :
    diluteFraction D * unitWeyl d ≤ volume.real (diluteBand d D) := by
  let p := (d:ℝ)/2
  have hp₀ : 0 < p := by unfold p; positivity
  change 2*D < p at hp
  have hp₁ : D < p := by linarith
  have hp₂ : D+1 < p := by linarith
  have hD₀ : 0 ≤ D := by linarith
  have hsub : innerBall d (D+1) ⊆ innerBall d D :=
    fun _ hx => lt_trans (lt_add_one D) hx
  rw [diluteBand, measureReal_sdiff hsub (measurableSet_innerBall _ _) (innerBall_finite hD₀).ne,
    diluteFraction,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (innerBall_lower hd hD₀ hp)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))).trans ?_
  rw [sub_mul,one_mul,sub_le_sub_iff_left,innerBall_volume hd hp₁,innerBall_volume hd hp₂,
    weyl_ratio (sub_pos.mpr hp₁) (sub_pos.mpr hp₂).le]
  apply mul_le_mul_of_nonneg_right _ (weyl_pos d zero_lt_one (sub_pos.mpr hp₁)).le
  have hr : (p-(D+1))/(p-D) ≤ Real.exp (-1/p) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ (sub_pos.mpr hp₁)]
    field_simp
    linarith
  have hh := Real.rpow_le_rpow (div_nonneg (sub_pos.mpr hp₂).le (sub_pos.mpr hp₁).le) hr hp₀.le
  rwa [← Real.exp_mul,div_mul_cancel₀ _ hp₀.ne'] at hh

end HighDimensionalNeumannPolya
