module

public import HighDimensionalNeumannPolya.SignedBisectorDirection
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
Quantitative stability of actual normalized momenta under cell-center
perturbations. The enlarged-cell constants give the radial and angular
bounds used by every signed bisector, uniformly at small scales.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open NormedSpace

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem norm_mul_normalized_sub_le (x y : V) (hy : y ≠ 0) :
    ‖x‖ * ‖normalize x - normalize y‖ ≤ 2 * ‖x - y‖ := by
  have he : ‖x‖ • (normalize x - normalize y) =
      (x - y) + (‖y‖ - ‖x‖) • normalize y := by
    rw [smul_sub, norm_smul_normalize, sub_smul, norm_smul_normalize]
    abel
  have hb := norm_add_le (x - y) ((‖y‖ - ‖x‖) • normalize y)
  rw [← he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x),
    norm_smul, Real.norm_eq_abs, norm_normalize hy, mul_one] at hb
  have hn : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
    simpa only [abs_sub_comm] using abs_norm_sub_norm_le x y
  linarith

theorem normalized_sub_norm_le (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖normalize x - normalize y‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  apply (le_div_iff₀ (norm_pos_iff.mpr hx)).mpr
  simpa only [mul_comm] using norm_mul_normalized_sub_le x y hy

theorem normalized_sub_norm_le_of_error {x y : V} {r δ η : ℝ}
    (hr : 0 < r) (hx : r ≤ ‖x‖) (hy : y ≠ 0)
    (herror : ‖x - y‖ ≤ δ) (hη : 0 ≤ η) (hδ : 2 * δ ≤ η * r) :
    ‖normalize x - normalize y‖ ≤ η := by
  have hb := norm_mul_normalized_sub_le x y hy
  have hprod := mul_le_mul_of_nonneg_left hx hη
  have hle : ‖x‖ * ‖normalize x - normalize y‖ ≤ ‖x‖ * η := by
    nlinarith
  exact le_of_mul_le_mul_left hle (hr.trans_le hx)

theorem enlargedMomentumCell_stability {x center : V} {u θ : ℝ}
    (hu : 0 < u) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hcenter : 99 * u / 100 ≤ ‖center‖)
    (herror : ‖x - center‖ ≤ u * θ / 10000) :
    98 * u / 100 ≤ ‖x‖ ∧ ‖normalize x - normalize center‖ ≤ θ / 1000 := by
  have hsmall : u * θ / 10000 ≤ u / 10000 := by
    nlinarith
  have hnorm := norm_sub_norm_le center x
  rw [norm_sub_rev] at hnorm
  have hx : 98 * u / 100 ≤ ‖x‖ := by linarith
  refine ⟨hx, normalized_sub_norm_le_of_error (by positivity) hx
    (norm_pos_iff.mp (by linarith : 0 < ‖center‖)) herror (by positivity) ?_⟩
  nlinarith

end Normed

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem enlargedMomentumPair_signed_lower
    {x y center₁ center₂ : V} {u₁ u₂ θ : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hcenter₁ : 99 * u₁ / 100 ≤ ‖center₁‖)
    (hcenter₂ : 99 * u₂ / 100 ≤ ‖center₂‖)
    (herror₁ : ‖x - center₁‖ ≤ u₁ * θ / 10000)
    (herror₂ : ‖y - center₂‖ ≤ u₂ * θ / 10000)
    (hsep : θ ≤ min ‖normalize center₁ - normalize center₂‖
      ‖normalize center₁ + normalize center₂‖)
    (σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1) :
    (98 * min u₁ u₂ * θ / 400) ≤
        σ * ⟪signedBisector σ τ (normalize center₁) (normalize center₂), x⟫_ℝ ∧
    (98 * min u₁ u₂ * θ / 400) ≤
        τ * ⟪signedBisector σ τ (normalize center₁) (normalize center₂), y⟫_ℝ := by
  have hx := enlargedMomentumCell_stability hu₁ hθ hθ1 hcenter₁ herror₁
  have hy := enlargedMomentumCell_stability hu₂ hθ hθ1 hcenter₂ herror₂
  have hc₁ : center₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hc₂ : center₂ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hb := signedBisector_radial_lower σ τ hσ hτ
    (normalize center₁) (normalize center₂) (norm_normalize hc₁) (norm_normalize hc₂)
    hθ hsep (by positivity : 0 < 98 * u₁ / 100) (by positivity : 0 < 98 * u₂ / 100)
    hx.1 hy.1 (by simpa only [NormedSpace.normalize] using
      (hx.2.trans (by linarith : θ / 1000 ≤ θ / 4)))
    (by simpa only [NormedSpace.normalize] using
      (hy.2.trans (by linarith : θ / 1000 ≤ θ / 4)))
  have hmin₁ := mul_le_mul_of_nonneg_right (min_le_left u₁ u₂) hθ.le
  have hmin₂ := mul_le_mul_of_nonneg_right (min_le_right u₁ u₂) hθ.le
  constructor <;> nlinarith [hb.1, hb.2]

end Inner

end HighDimensionalNeumannPolya
