module

public import HighDimensionalNeumannPolya.TailHeatKernel
public import HighDimensionalNeumannPolya.TailHeatIntegral
public import HighDimensionalNeumannPolya.TailDensity
public import HighDimensionalNeumannPolya.OperatorNormTriangles

/-! Localization on an arbitrary finite-volume spatial set. -/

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
variable {b : ℝ≥0} (hb : 0 < (b:ℝ)) (hb' : (b:ℝ) ≤ 1)

include hb in
theorem localized (hd : 4 ≤ d) (hf : volume (Ω : Set (Point d)) < ∞) :
    IsHilbertSchmidt ((symbol d hb).operator volume * positionProjection Ω) ∧
    hilbertSchmidtNorm ((symbol d hb).operator volume * positionProjection Ω) ^ 2 ≤
      volume.real (Ω : Set (Point d)) * (cost b * unitWeyl d) := by
  have hi := Y_integrable d hb
  refine ⟨positionLocalizedMultiplier_isHilbertSchmidt Ω hf _ hi,?_⟩
  rw [hilbertSchmidtNorm_sq,positionLocalizedMultiplier_hilbertSchmidtSq_eq Ω hf,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (show 0 ≤ domainVolume (Ω : Set (Point d)) from ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Y_mass hd hb) ENNReal.toReal_nonneg

theorem diff_localized {R : FreeL2 d →L[ℂ] FreeL2 d}
    (hr : IsHilbertSchmidt R) {F : FreeL2 d →L[ℂ] FreeL2 d} (hf : ‖F‖ ≤ 1) :
    hilbertSchmidtNorm (F * R * positionProjection Ω) ≤ hilbertSchmidtNorm R := by
  have h := hilbertSchmidtNorm_comp_right_le (hr.comp_left F) (positionProjection Ω)
  refine h.trans ((mul_le_of_le_one_left (hilbertSchmidtNorm_nonneg _)
    (norm_positionProjection_le Ω)).trans ?_)
  exact (hilbertSchmidtNorm_comp_left_le hr F).trans
    (mul_le_of_le_one_left (hilbertSchmidtNorm_nonneg _) hf)

end TailHeat

namespace NormalizedDomain
open TailHeat
variable (X : NormalizedDomain) (hq : 0 < q)
  {b : ℝ≥0} (hb : 0 < (b:ℝ)) (hb' : (b:ℝ) ≤ 1) (hd : 4 ≤ X.d)

include hb hb' hd in
theorem heat_error :
    hilbertSchmidtNorm (diff hb X.Ω.domain)^2 ≤ price * b * X.B := by
  rw [diff_sq hb X.Ω.volume_lt_top X.Ω.volume_pos,X.B_surface]
  exact integral_error hd hb hb' X.Ω.volume_lt_top X.Ω.volume_pos

set_option maxHeartbeats 700000 in
include hb hb' hd hq in
theorem heat_local {S : Opens (Point X.d)} (hs : volume (S : Set (Point X.d)) < ∞) :
    hilbertSchmidtNorm (X.F hq * sharpK X.d * (heat X.Ω.domain b * positionProjection S)) ^ 2 ≤
      2 * (q * (volume.real (S : Set (Point X.d)) * (cost b * unitWeyl X.d))) +
        2 * (price * b * X.B) := by
  have hy := localized hb hd hs
  have hr := diff_hs hb X.Ω.volume_lt_top
  let A := X.front hq * ((symbol X.d hb).operator volume * positionProjection S)
  let D := X.F hq * diff hb X.Ω.domain * positionProjection S
  have ha : IsHilbertSchmidt A := hy.1.comp_left _
  have he : IsHilbertSchmidt D := (hr.comp_left _).comp_right _
  have ha' : hilbertSchmidtNorm A ^ 2 ≤
      q * (volume.real (S : Set (Point X.d)) * (cost b * unitWeyl X.d)) := by
    have h := (hilbertSchmidtNorm_comp_left_le hy.1 (X.front hq)).trans
      (mul_le_mul_of_nonneg_right (X.F_small hq) (hilbertSchmidtNorm_nonneg _))
    refine (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) h 2).trans ?_
    rw [mul_pow,Real.sq_sqrt hq.le]
    exact mul_le_mul_of_nonneg_left hy.2 hq.le
  have hd' : hilbertSchmidtNorm D ^ 2 ≤ price * b * X.B :=
    (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _)
      (diff_localized hr (X.F_norm_le hq)) 2).trans (X.heat_error hb hb' hd)
  have hie : X.F hq * sharpK X.d * (heat X.Ω.domain b * positionProjection S) = A-D := by
    simp only [A,D,front,diff,mul_sub,sub_mul,mul_assoc,sub_sub_cancel]
  rw [hie]
  refine (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_sub_le ha he)
    2).trans ?_
  nlinarith only [ha',hd',sq_nonneg (hilbertSchmidtNorm A - hilbertSchmidtNorm D)]

end NormalizedDomain
end HighDimensionalNeumannPolya
