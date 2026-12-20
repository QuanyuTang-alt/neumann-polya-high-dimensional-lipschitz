module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
The actual signed bisector used on a pair of separated momentum cells.
All four sign assignments are permitted, each with its own direction.
The lower bound is stable under the prescribed angular perturbation.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def unitBisector (v w : V) : V := ‖v + w‖⁻¹ • (v + w)

theorem unitBisector_norm (v w : V) (hne : ‖v + w‖ ≠ 0) :
    ‖unitBisector v w‖ = 1 := by
  rw [unitBisector, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hne]

theorem unitBisector_inner_left (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hne : ‖v + w‖ ≠ 0) :
    ⟪unitBisector v w, v⟫_ℝ = ‖v + w‖ / 2 := by
  have hn := norm_add_sq_real v w
  rw [hv, hw] at hn
  have hi : ⟪v + w, v⟫_ℝ = ‖v + w‖ ^ 2 / 2 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, hv, real_inner_comm v w]
    nlinarith only [hn]
  rw [unitBisector, real_inner_smul_left, hi]
  field_simp

theorem unitBisector_inner_right (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hne : ‖v + w‖ ≠ 0) :
    ⟪unitBisector v w, w⟫_ℝ = ‖v + w‖ / 2 := by
  simpa only [unitBisector, add_comm] using
    unitBisector_inner_left w v hw hv (by simpa only [add_comm] using hne)

def signedBisector (σ τ : ℝ) (v w : V) : V :=
  unitBisector (σ • v) (τ • w)

theorem signed_sum_norm_le_separation (σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1)
    (v w : V) {θ : ℝ} (hsep : θ ≤ min ‖v - w‖ ‖v + w‖) :
    θ ≤ ‖σ • v + τ • w‖ := by
  have hm := hsep.trans (min_le_left _ _)
  have hp := hsep.trans (min_le_right _ _)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hσ with rfl | rfl <;>
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hτ with rfl | rfl
  · simpa using hp
  · simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using hm
  · simpa [add_comm, ← sub_eq_add_neg, norm_sub_rev] using hm
  · simpa only [neg_one_smul, ← neg_add, norm_neg] using hp

theorem signedBisector_norm (σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1)
    (v w : V) {θ : ℝ} (hθ : 0 < θ) (hsep : θ ≤ min ‖v - w‖ ‖v + w‖) :
    ‖signedBisector σ τ v w‖ = 1 :=
  unitBisector_norm _ _
    (ne_of_gt (hθ.trans_le (signed_sum_norm_le_separation σ τ hσ hτ v w hsep)))

theorem signedBisector_inner_left (σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1)
    (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {θ : ℝ} (hθ : 0 < θ) (hsep : θ ≤ min ‖v - w‖ ‖v + w‖) :
    σ * ⟪signedBisector σ τ v w, v⟫_ℝ = ‖σ • v + τ • w‖ / 2 := by
  have hnv : ‖σ • v‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσ, hv, one_mul]
  have hnw : ‖τ • w‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hτ, hw, one_mul]
  have hn := ne_of_gt (hθ.trans_le (signed_sum_norm_le_separation σ τ hσ hτ v w hsep))
  simpa only [signedBisector, real_inner_smul_right] using
    unitBisector_inner_left (σ • v) (τ • w) hnv hnw hn

theorem signedBisector_inner_right (σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1)
    (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {θ : ℝ} (hθ : 0 < θ) (hsep : θ ≤ min ‖v - w‖ ‖v + w‖) :
    τ * ⟪signedBisector σ τ v w, w⟫_ℝ = ‖σ • v + τ • w‖ / 2 := by
  have hnv : ‖σ • v‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσ, hv, one_mul]
  have hnw : ‖τ • w‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hτ, hw, one_mul]
  have hn := ne_of_gt (hθ.trans_le (signed_sum_norm_le_separation σ τ hσ hτ v w hsep))
  simpa only [signedBisector, real_inner_smul_right] using
    unitBisector_inner_right (σ • v) (τ • w) hnv hnw hn

theorem signed_inner_stable {σ : ℝ} (hσ : |σ| = 1) {e v z : V}
    (he : ‖e‖ = 1) {δ : ℝ} (hz : ‖z - v‖ ≤ δ) :
    σ * ⟪e, v⟫_ℝ - δ ≤ σ * ⟪e, z⟫_ℝ := by
  have hi : |⟪e, z - v⟫_ℝ| ≤ δ :=
    (abs_real_inner_le_norm e (z - v)).trans (by rw [he, one_mul]; exact hz)
  have hs : |σ * ⟪e, z - v⟫_ℝ| ≤ δ := by rw [abs_mul, hσ, one_mul]; exact hi
  rw [inner_sub_right, mul_sub] at hs
  have hh := (abs_le.mp hs).1
  linarith

theorem signedBisector_nearby_lower (σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1)
    (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {θ : ℝ} (hθ : 0 < θ) (hsep : θ ≤ min ‖v - w‖ ‖v + w‖)
    {v' w' : V} {δ : ℝ} (hv' : ‖v' - v‖ ≤ δ) (hw' : ‖w' - w‖ ≤ δ) :
    θ / 2 - δ ≤ σ * ⟪signedBisector σ τ v w, v'⟫_ℝ ∧
      θ / 2 - δ ≤ τ * ⟪signedBisector σ τ v w, w'⟫_ℝ := by
  have hn := signedBisector_norm σ τ hσ hτ v w hθ hsep
  have hsum := signed_sum_norm_le_separation σ τ hσ hτ v w hsep
  have hl := signed_inner_stable hσ hn hv'
  have hr := signed_inner_stable hτ hn hw'
  rw [signedBisector_inner_left σ τ hσ hτ v w hv hw hθ hsep] at hl
  rw [signedBisector_inner_right σ τ hσ hτ v w hv hw hθ hsep] at hr
  constructor <;> linarith

theorem signedBisector_radial_lower (σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1)
    (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {θ : ℝ} (hθ : 0 < θ) (hsep : θ ≤ min ‖v - w‖ ‖v + w‖)
    {x y : V} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hx : r₁ ≤ ‖x‖) (hy : r₂ ≤ ‖y‖)
    (hdirx : ‖‖x‖⁻¹ • x - v‖ ≤ θ / 4)
    (hdiry : ‖‖y‖⁻¹ • y - w‖ ≤ θ / 4) :
    r₁ * θ / 4 ≤ σ * ⟪signedBisector σ τ v w, x⟫_ℝ ∧
      r₂ * θ / 4 ≤ τ * ⟪signedBisector σ τ v w, y⟫_ℝ := by
  have hb := signedBisector_nearby_lower σ τ hσ hτ v w hv hw hθ hsep hdirx hdiry
  have hex : x = ‖x‖ • (‖x‖⁻¹ • x) := by
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hr₁.trans_le hx)), one_smul]
  have hey : y = ‖y‖ • (‖y‖⁻¹ • y) := by
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hr₂.trans_le hy)), one_smul]
  constructor
  · have hm := mul_le_mul hx (by linarith only [hb.1] :
        θ / 4 ≤ σ * ⟪signedBisector σ τ v w, ‖x‖⁻¹ • x⟫_ℝ)
      (by positivity : 0 ≤ θ / 4) (norm_nonneg x)
    conv_rhs => rw [hex, real_inner_smul_right]
    nlinarith only [hm]
  · have hm := mul_le_mul hy (by linarith only [hb.2] :
        θ / 4 ≤ τ * ⟪signedBisector σ τ v w, ‖y‖⁻¹ • y⟫_ℝ)
      (by positivity : 0 ≤ θ / 4) (norm_nonneg y)
    conv_rhs => rw [hey, real_inner_smul_right]
    nlinarith only [hm]

end HighDimensionalNeumannPolya
