module

public import HighDimensionalNeumannPolya.HeatDirectionalEnergy

/-! Pointwise representatives for the two quadratic estimates used in
the approximation of the spatial projection. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞)
  {s : ℝ≥0}

theorem heatPosition_distance_one (s : ℝ≥0) (x : Point d) :
    ‖positionIndicator Ω x - heatPositionIndicator Ω s x‖ ≤ 1 := by
  have h := heatReal_mem Ω s x
  rw [← heatReal_eq Ω s x]
  by_cases hx : x ∈ (Ω : Set (Point d))
  · rw [positionIndicator,indicator_of_mem hx,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.2)]
    exact sub_le_self _ h.1
  · simpa [positionIndicator,hx,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

theorem heatPosition_error_sq (ht : s ≤ 1/4) :
    Integrable (fun x => ‖positionIndicator Ω x - heatPositionIndicator Ω s x‖^2) ∧
      (∫ x, ‖positionIndicator Ω x - heatPositionIndicator Ω s x‖^2) ≤ 2 * surfaceVolume Ω hf := by
  have hi : Integrable (fun x => ‖positionIndicator Ω x - heatPositionIndicator Ω s x‖) :=
    ((integrable_positionIndicator Ω hf).sub (integrable_heatPositionIndicator Ω hf s)).norm
  have hb (x : Point d) : ‖positionIndicator Ω x - heatPositionIndicator Ω s x‖^2 ≤
      ‖positionIndicator Ω x - heatPositionIndicator Ω s x‖ :=
    pow_le_of_le_one (norm_nonneg _) (heatPosition_distance_one Ω s x) (by decide)
  have hj : Integrable (fun x => ‖positionIndicator Ω x - heatPositionIndicator Ω s x‖^2) :=
    hi.mono' (hi.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hb x)
  exact ⟨hj,(integral_mono hj hi hb).trans (heatPosition_distance_bound Ω hf ht)⟩

theorem heatPosition_shift_sq (hs : 0 < s) (ht : s ≤ 1/4) {e : Point d} (he : ‖e‖ = 1) (t : ℝ) :
    Integrable (fun x => ‖heatPositionIndicator Ω s (x+t • e) - heatPositionIndicator Ω s x‖ ^ 2) ∧
    (∫ x, ‖heatPositionIndicator Ω s (x+t • e) - heatPositionIndicator Ω s x‖ ^ 2) ≤
      t^2 * heatDirectionEnergy (domainIndicator Ω hf) s e := by
  let f := freeHeat s (domainIndicator Ω hf)
  have heq : f =ᵐ[volume] heatPositionIndicator Ω s :=
    by rw [show f = heatPositionL2 Ω hf s from (heatPositionL2_eq_freeHeat Ω hf s).symm]; exact heatPositionL2_coeFn Ω hf s
  have ha : Integrable (f : Point d → ℂ) := (integrable_heatPositionIndicator Ω hf s).congr heq.symm
  have hb := heatDirectionEnergy_translation (domainIndicator Ω hf) hs ht ha he t
  let g := spatialTranslation (t • e) f - f
  have hg : (fun x => ‖g x‖^2) =ᵐ[volume]
      fun x => ‖heatPositionIndicator Ω s (x+t • e) - heatPositionIndicator Ω s x‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub (spatialTranslation (t • e) f) f,
      spatialTranslation_coeFn (t • e) f,heq,
      (measurePreserving_add_right volume (t • e)).quasiMeasurePreserving.ae_eq_comp heq]
      with x h h₁ h₂ h₃
    change f (x+t • e) = heatPositionIndicator Ω s (x+t • e) at h₃
    simp only [g,h,Pi.sub_apply,h₁,h₂,h₃]
  exact ⟨(integrable_norm_sq g).congr hg,by rw [← integral_congr_ae hg,integral_norm_sq]; exact hb⟩

end HighDimensionalNeumannPolya
