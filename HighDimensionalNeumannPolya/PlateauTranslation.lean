module

public import HighDimensionalNeumannPolya.HeatPlateau
public import HighDimensionalNeumannPolya.GaussianDisplacementEnergy

/-! First differences of the plateau in L¹, with separate prices for the
heat deficit and for a single directional energy. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞)
  {s : ℝ≥0}

include hf in
theorem integrable_plateauIndicator (s : ℝ≥0) : Integrable (plateauIndicator Ω s) := by
  have ha := (integrable_positionIndicator Ω hf).norm
  have hb := ((integrable_positionIndicator Ω hf).sub (integrable_heatPositionIndicator Ω hf s)).norm
  apply (ha.add (hb.const_mul 4)).mono' (measurable_plateauIndicator Ω s).aestronglyMeasurable
  filter_upwards with x
  exact (norm_le_norm_add_norm_sub (positionIndicator Ω x) (plateauIndicator Ω s x)).trans
    (add_le_add le_rfl (plateauIndicator_distance Ω s x))

theorem plateau_distance_bound (ht : s ≤ 1/4) :
    (∫ x, ‖positionIndicator Ω x - plateauIndicator Ω s x‖) ≤ 8 * surfaceVolume Ω hf := by
  have hi := integrable_positionIndicator Ω hf
  refine (integral_mono (hi.sub (integrable_plateauIndicator Ω hf s)).norm
    ((hi.sub (integrable_heatPositionIndicator Ω hf s)).norm.const_mul 4)
    (plateauIndicator_distance Ω s)).trans ?_
  simp only [Pi.sub_apply,integral_const_mul]
  linarith only [heatPosition_distance_bound Ω hf ht]

theorem plateau_pointwise (s : ℝ≥0) (x y : Point d) {r : ℝ} (hr : 0 < r) :
    ‖plateauIndicator Ω s y - plateauIndicator Ω s x‖ ≤
      8 * r * ‖positionIndicator Ω x - heatPositionIndicator Ω s x‖^2 +
      (16 + 8 * r⁻¹) * ‖heatPositionIndicator Ω s y - heatPositionIndicator Ω s x‖^2 := by
  have hi : realIndicator Ω x = 0 ∨ realIndicator Ω x = 1 := by
    by_cases h : x ∈ (Ω : Set (Point d)) <;> simp [realIndicator,h]
  have he : positionIndicator Ω x = (realIndicator Ω x : ℂ) := by
    by_cases h : x ∈ (Ω : Set (Point d)) <;> simp [positionIndicator,realIndicator,h]
  have h := heatPlateau_change hi (heatPositionIndicator Ω s y).re (heatPositionIndicator Ω s x).re
  rw [plateauIndicator,plateauIndicator,he]
  conv_rhs => rw [← heatReal_eq Ω s x,← heatReal_eq Ω s y]
  simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine h.trans ?_
  generalize |(heatPositionIndicator Ω s y).re - (heatPositionIndicator Ω s x).re| = u
  generalize |realIndicator Ω x - (heatPositionIndicator Ω s x).re| = v
  field_simp
  nlinarith only [sq_nonneg (u-r*v)]

theorem plateau_translation_bound (hs : 0 < s) (ht : s ≤ 1/4) {e : Point d} (he : ‖e‖ = 1)
    {r t : ℝ} (hr : 0 < r) (hp : 0 < t) :
    (∫ x, ‖plateauIndicator Ω s (x+t • e) - plateauIndicator Ω s x‖) ≤
      t * (16 * r * surfaceVolume Ω hf +
        (16 * t + 8 * r⁻¹) * heatDirectionEnergy (domainIndicator Ω hf) s e) := by
  have hi := integrable_plateauIndicator Ω hf s
  obtain ⟨ha,ha'⟩ := heatPosition_error_sq Ω hf ht
  obtain ⟨hb,hb'⟩ := heatPosition_shift_sq Ω hf hs ht he t
  have h₁ := ha.const_mul (8*(t*r))
  have h₂ := hb.const_mul (16+8*(t*r)⁻¹)
  refine (integral_mono (((hi.comp_add_right (t • e)).sub hi).norm) (h₁.add h₂)
    (fun x => plateau_pointwise Ω s x _ (mul_pos hp hr))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ 8*(t*r)))
    (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 16+8*(t*r)⁻¹))).trans_eq ?_
  field_simp
  ring

end HighDimensionalNeumannPolya
