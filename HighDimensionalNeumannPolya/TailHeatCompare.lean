module

public import HighDimensionalNeumannPolya.TailHeatSet

/-! Heat content on a subset from the squared local heat density
of the enclosing domain. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {q : ℝ} {Ω : Opens (Point d)}
namespace TailHeat
variable {S : Opens (Point d)} {b : ℝ≥0} {t : ℝ}

theorem pairing (hf : volume (S : Set (Point d)) < ∞) (b : ℝ≥0) :
    heatPairing b (domainIndicator S hf) =
      ∫ x in (S : Set (Point d)), (heatPositionIndicator S b x).re := by
  rw [heatPairing_eq_inner,← heatPositionL2_eq_freeHeat S hf,L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) (domainIndicator S hf) (heatPositionL2 S hf b)),
    ← integral_indicator S.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [domainIndicator_eq_positionIndicator S hf,heatPositionL2_coeFn S hf b]
    with x hx hy
  rw [hx,hy]
  by_cases h : x ∈ (S : Set (Point d))
  · rw [positionIndicator,indicator_of_mem h,indicator_of_mem h,RCLike.inner_apply,map_one,mul_one]
    rfl
  simp [positionIndicator,h]

theorem parcel_heat (hf : volume (Ω : Set (Point d)) < ∞)
    (hfin : volume (S : Set (Point d)) < ∞) (hs : S ≤ Ω)
    (hb : b ≤ 1/8) (ht : 0 < t) :
    t * heatPairing (1/8) (domainIndicator S hfin) ≤
      t^2 * volume.real (S : Set (Point d)) + parcel Ω S b := by
  refine (mul_le_mul_of_nonneg_left (heatPairing_antitone hb _) ht.le).trans ?_
  rw [pairing,← integral_const_mul]
  have hi := (integrable_heatPositionIndicator S hfin b).re.const_mul t
  have hj := (parcel_int hf b).integrableOn (s:=(S : Set (Point d)))
  have hc : IntegrableOn (fun _ => t^2) (S : Set (Point d)) := integrableOn_const hfin.ne
  have hh : (∫ x in (S : Set (Point d)), t * (heatPositionIndicator S b x).re) ≤
      ∫ x in (S : Set (Point d)), t^2 + ‖heatPositionIndicator Ω b x‖ ^2 := by
    apply integral_mono hi.integrableOn (hc.add hj)
    intro x
    refine (mul_le_mul_of_nonneg_left ((mono hs b x).trans (Complex.re_le_norm _)) ht.le).trans ?_
    change t * _ ≤ t^2 + _
    nlinarith only [sq_nonneg (t-‖heatPositionIndicator Ω b x‖),sq_nonneg t,
      sq_nonneg ‖heatPositionIndicator Ω b x‖]
  rw [integral_add hc hj,setIntegral_const,smul_eq_mul,mul_comm _ (t^2)] at hh
  exact hh

end TailHeat
end HighDimensionalNeumannPolya
