module

public import HighDimensionalNeumannPolya.HeatSurfaceVolume
public import HighDimensionalNeumannPolya.BoundedSymbolProducts

/-! Geometric consequences of the localized heat integral. -/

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

theorem spatial_symbol_mul (a b : BoundedSymbol (Point d)) :
    fourierConjugateSymbol a * fourierConjugateSymbol b =
      fourierConjugateSymbol (boundedSymbolMul a b) := by
  ext1 f
  rw [mul_apply_eq_comp,fourierConjugateSymbol_apply,fourierConjugateSymbol_apply,
    fourierInv_fourier_eq,fourierConjugateSymbol_apply,boundedSymbolMul_operator,
    mul_apply_eq_comp]

namespace TailHeat
variable {S : Opens (Point d)} {b : ℝ≥0}

def parcel (Ω S : Opens (Point d)) (b : ℝ≥0) :=
  ∫ x in (S : Set (Point d)), ‖heatPositionIndicator Ω b x‖ ^ 2

theorem parcel_int (hf : volume (Ω : Set (Point d)) < ∞) (b : ℝ≥0) :
    Integrable (fun x => ‖heatPositionIndicator Ω b x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (measurable_heatPositionIndicator Ω b).aestronglyMeasurable).mp
    (memLp_heatPositionIndicator Ω hf b)

theorem parcel_vol (hf : volume (Ω : Set (Point d)) < ∞)
    (hs : S ≤ Ω) (hb : b ≤ 1/4) :
    volume.real (S : Set (Point d)) ≤ parcel Ω S b + 4*surfaceVolume Ω hf := by
  have hsf : volume (S : Set (Point d)) < ∞ := lt_of_le_of_lt (measure_mono hs) hf
  have hi : Integrable (fun x => ‖positionIndicator Ω x - heatPositionIndicator Ω b x‖) :=
    ((integrable_positionIndicator Ω hf).sub (integrable_heatPositionIndicator Ω hf b)).norm
  have hj := (parcel_int hf b).integrableOn (s := (S : Set (Point d)))
  have hh : (∫ _ in (S : Set (Point d)), (1:ℝ)) ≤
      ∫ x in (S : Set (Point d)), ‖heatPositionIndicator Ω b x‖^2 +
        2*‖positionIndicator Ω x - heatPositionIndicator Ω b x‖ := by
    apply setIntegral_mono_on (integrableOn_const hsf.ne) (hj.add (hi.const_mul 2).integrableOn)
      S.isOpen.measurableSet
    intro x hx
    have he : positionIndicator Ω x = 1 := indicator_of_mem (hs hx) _
    simp only [Pi.add_apply,he]
    have hp := norm_sub_norm_le (1:ℂ) (heatPositionIndicator Ω b x)
    rw [norm_one] at hp
    nlinarith only [hp,sq_nonneg (1-‖heatPositionIndicator Ω b x‖)]
  rw [setIntegral_const,smul_eq_mul,mul_one,integral_add hj (hi.const_mul 2).integrableOn,
    integral_const_mul] at hh
  have hu := (setIntegral_le_integral (s:=(S : Set (Point d))) hi
    (Eventually.of_forall fun _ => norm_nonneg _)).trans (heatPosition_distance_bound Ω hf hb)
  unfold parcel
  refine hh.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem mono (hs : S ≤ Ω) (b : ℝ≥0) (x : Point d) :
    (heatPositionIndicator S b x).re ≤ (heatPositionIndicator Ω b x).re := by
  have ha := integrable_gaussianTranslatedIndicator_at S b x
  have hb := integrable_gaussianTranslatedIndicator_at Ω b x
  change RCLike.re (heatPositionIndicator S b x) ≤ RCLike.re (heatPositionIndicator Ω b x)
  rw [heatPositionIndicator,heatPositionIndicator,← integral_re ha,← integral_re hb]
  apply integral_mono ha.re hb.re
  intro z
  let y := x + heatDisplacement b z
  change (positionIndicator S y).re ≤ (positionIndicator Ω y).re
  by_cases h : y ∈ (S : Set (Point d))
  · simp [positionIndicator,h,show y ∈ (Ω : Set (Point d)) from hs h]
  by_cases g : y ∈ (Ω : Set (Point d)) <;> simp [positionIndicator,h,g]

end TailHeat
end HighDimensionalNeumannPolya
