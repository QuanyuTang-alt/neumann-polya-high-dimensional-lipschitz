module

public import HighDimensionalNeumannPolya.DampedPositionTrace
public import HighDimensionalNeumannPolya.HeatScale
public import HighDimensionalNeumannPolya.PositionKernelRows

/-! The unnormalized heat deficit and the exact L¹ error of Gaussian averaging. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞)

def surfaceVolume (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞) : ℝ :=
  domainVolume (Ω : Set (Point d)) - heatPairing (1/4) (domainIndicator Ω hf)

theorem surfaceVolume_nonneg : 0 ≤ surfaceVolume Ω hf := by
  rw [surfaceVolume,← norm_domainIndicator_sq Ω hf]
  exact sub_nonneg.mpr (heatPairing_le_norm_sq _ _)

theorem surfaceVolume_eq (hp : 0 < volume (Ω : Set (Point d))) :
    surfaceVolume Ω hf = domainVolume (Ω : Set (Point d)) * normalizedHeatLoss Ω hf (1/4) :=
  (mul_div_cancel₀ _ (domainVolume_pos hp hf).ne').symm

theorem heatReal_mem (s : ℝ≥0) (x : Point d) :
    (heatPositionIndicator Ω s x).re ∈ Icc (0:ℝ) 1 :=
  ⟨heatPositionIndicator_re_nonneg Ω s x,
    (Complex.re_le_norm _).trans (norm_heatPositionIndicator_le_one Ω s x)⟩

theorem heatReal_eq (s : ℝ≥0) (x : Point d) :
    ((heatPositionIndicator Ω s x).re : ℂ) = heatPositionIndicator Ω s x :=
  (Complex.conj_eq_iff_re.mp (conj_heatPositionIndicator Ω s x))

theorem integral_positionReal :
    (∫ x, (positionIndicator Ω x).re) = domainVolume (Ω : Set (Point d)) := by
  have he : (fun x => (positionIndicator Ω x).re) = realIndicator Ω := by
    funext x
    by_cases h : x ∈ (Ω : Set (Point d)) <;> simp [positionIndicator,realIndicator,h]
  rw [he,realIndicator,integral_indicator Ω.isOpen.measurableSet,setIntegral_const]
  simp [domainVolume,Measure.real]

include hf in
theorem integral_heatReal (s : ℝ≥0) :
    (∫ x, (heatPositionIndicator Ω s x).re) = domainVolume (Ω : Set (Point d)) := by
  rw [← integral_positionReal Ω]
  exact (integral_re (integrable_heatPositionIndicator Ω hf s)).trans
    ((congrArg Complex.re (integral_heatPositionIndicator Ω hf s)).trans
      (integral_re (integrable_positionIndicator Ω hf)).symm)

theorem heatPosition_distance (s : ℝ≥0) (x : Point d) :
    ‖positionIndicator Ω x - heatPositionIndicator Ω s x‖ =
      (positionIndicator Ω x).re + (heatPositionIndicator Ω s x).re -
      2 * RCLike.re ⟪positionIndicator Ω x, heatPositionIndicator Ω s x⟫_ℂ := by
  have h := heatReal_mem Ω s x
  conv_lhs => rw [← heatReal_eq Ω s x]
  by_cases hx : x ∈ (Ω : Set (Point d))
  · simp only [positionIndicator,indicator_of_mem hx,Complex.one_re,
      RCLike.inner_apply, map_one,mul_one]
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h.2)]
    change _ = 1 + _ - 2 * (heatPositionIndicator Ω s x).re
    ring
  · simp [positionIndicator,hx,Real.norm_eq_abs,abs_of_nonneg h.1]

theorem integral_heatPosition_distance (s : ℝ≥0) :
    (∫ x, ‖positionIndicator Ω x - heatPositionIndicator Ω s x‖) =
      2 * (domainVolume (Ω : Set (Point d)) - heatPairing s (domainIndicator Ω hf)) := by
  have hi := integrable_positionIndicator Ω hf
  have hj := integrable_heatPositionIndicator Ω hf s
  have hk := L2.integrable_inner (𝕜:=ℂ) (domainIndicator Ω hf) (heatPositionL2 Ω hf s)
  have he : (fun x => ⟪domainIndicator Ω hf x, heatPositionL2 Ω hf s x⟫_ℂ) =ᵐ[volume]
      fun x => ⟪positionIndicator Ω x, heatPositionIndicator Ω s x⟫_ℂ := by
    filter_upwards [domainIndicator_eq_positionIndicator Ω hf,heatPositionL2_coeFn Ω hf s] with x h k
    rw [h,k]
  simp_rw [heatPosition_distance]
  have hi' : Integrable (fun x => (positionIndicator Ω x).re) := hi.re
  have hj' : Integrable (fun x => (heatPositionIndicator Ω s x).re) := hj.re
  have hs : Integrable (fun x => (positionIndicator Ω x).re +
      (heatPositionIndicator Ω s x).re) := hi'.add hj'
  rw [integral_sub hs ((hk.congr he).re.const_mul _),
    integral_add hi' hj',integral_positionReal,integral_heatReal Ω hf,
    integral_const_mul,integral_re (hk.congr he),← integral_congr_ae he,
    heatPairing_eq_inner,← heatPositionL2_eq_freeHeat Ω hf,L2.inner_def]
  ring

theorem heatPosition_distance_bound {s : ℝ≥0} (hs : s ≤ 1/4) :
    (∫ x, ‖positionIndicator Ω x - heatPositionIndicator Ω s x‖) ≤ 2 * surfaceVolume Ω hf := by
  rw [integral_heatPosition_distance Ω hf,surfaceVolume]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (heatPairing_antitone hs _) _) (by norm_num)

end HighDimensionalNeumannPolya
