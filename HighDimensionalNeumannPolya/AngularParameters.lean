module

public import HighDimensionalNeumannPolya.RadiusConcentration
public import HighDimensionalNeumannPolya.FrameDisplacement

/-!
The source's joint angular variables (g, ell_r), on actual Euclidean
momentum. Lipschitz tests of these variables have same-direction mean
differences of order |rho-sigma|/sqrt(d).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def angularParameters (ε : ℝ≥0) (r y : Point d) : ℝ × ℝ :=
  (regularization ε (momentumToFrequency y), ⟪y, r⟫_ℝ)

theorem continuous_angularParameters (ε : ℝ≥0) (r : Point d) :
    Continuous (angularParameters ε r) :=
  ((regularization_continuous ε).comp momentumToFrequency_continuous).prodMk
    (continuous_id.inner continuous_const)

def angularProfile (ε : ℝ≥0) (r : Point d) (a : ℝ × ℝ → ℝ) (y : Point d) : ℝ :=
  a (angularParameters ε r y)

theorem continuous_angularProfile (ε : ℝ≥0) (r : Point d) {a : ℝ × ℝ → ℝ}
    (ha : Continuous a) : Continuous (angularProfile ε r a) :=
  ha.comp (continuous_angularParameters ε r)

theorem lipschitz_pair_abs_sub_le {a : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a) (x y : ℝ × ℝ) :
    |a x - a y| ≤ K * (|x.1 - y.1| + |x.2 - y.2|) := by
  have h := ha.dist_le_mul x y
  simp only [Real.dist_eq, Prod.dist_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (max_le (by linarith only [abs_nonneg (x.2 - y.2)])
      (by linarith only [abs_nonneg (x.1 - y.1)])) K.coe_nonneg)

theorem angularProfile_sub_le (ε : ℝ≥0) (r x y : Point d)
    {a : ℝ × ℝ → ℝ} {K : ℝ≥0} (ha : LipschitzWith K a) :
    |angularProfile ε r a x - angularProfile ε r a y| ≤ K *
      (|regularization ε (momentumToFrequency x) -
          regularization ε (momentumToFrequency y)| + |⟪x - y, r⟫_ℝ|) := by
  simpa only [angularProfile, angularParameters, inner_sub_left] using
    lipschitz_pair_abs_sub_le ha (angularParameters ε r x) (angularParameters ε r y)

theorem integral_sphere_linear_same_direction_sub_le (hd : 0 < d)
    (r : Point d) (ρ σ : ℝ) :
    (∫ θ : UnitSphere d, |⟪ρ • (θ : Point d) - σ • (θ : Point d), r⟫_ℝ|
      ∂sphereAverage d) ≤ |ρ - σ| * ‖r‖ / Real.sqrt d := by
  simp_rw [← sub_smul, real_inner_smul_left, abs_mul]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integral_sphere_abs_inner_le hd r)
    (abs_nonneg _)).trans_eq (by ring)

theorem integral_sphere_angularProfile_sub_le (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) (ρ σ : ℝ)
    {a : ℝ × ℝ → ℝ} {K : ℝ≥0} (ha : LipschitzWith K a) :
    (∫ θ : UnitSphere d,
      |angularProfile ε r a (ρ • (θ : Point d)) -
        angularProfile ε r a (σ • (θ : Point d))| ∂sphereAverage d) ≤
      K * (40 * ε + ‖r‖) * |ρ - σ| / Real.sqrt d := by
  have hg (t : ℝ) : Continuous (fun θ : UnitSphere d =>
      regularization ε (momentumToFrequency (t • (θ : Point d)))) :=
    (regularization_continuous ε).comp (momentumToFrequency_continuous.comp
      (continuous_subtype_val.const_smul t))
  have hi₁ : Integrable (fun θ : UnitSphere d =>
      |regularization ε (momentumToFrequency (ρ • (θ : Point d))) -
        regularization ε (momentumToFrequency (σ • (θ : Point d)))|)
      (sphereAverage d) := by
    simpa only [Pi.sub_apply] using
      (integrable_sphere_continuous ((hg ρ).sub (hg σ))).abs
  have hi₂ := integrable_sphere_continuous (show Continuous (fun θ : UnitSphere d =>
      |⟪ρ • (θ : Point d) - σ • (θ : Point d), r⟫_ℝ|) by fun_prop)
  have h : (∫ θ : UnitSphere d,
      |angularProfile ε r a (ρ • (θ : Point d)) -
        angularProfile ε r a (σ • (θ : Point d))| ∂sphereAverage d) ≤
      ∫ θ : UnitSphere d, K *
        (|regularization ε (momentumToFrequency (ρ • (θ : Point d))) -
          regularization ε (momentumToFrequency (σ • (θ : Point d)))| +
          |⟪ρ • (θ : Point d) - σ • (θ : Point d), r⟫_ℝ|) ∂sphereAverage d :=
    integral_mono (integrable_sphere_continuous (show Continuous _ from
      ((continuous_angularProfile ε r ha.continuous).comp
        (continuous_subtype_val.const_smul ρ)).sub
      ((continuous_angularProfile ε r ha.continuous).comp
        (continuous_subtype_val.const_smul σ)) |>.abs))
      ((hi₁.add hi₂).const_mul K) (fun θ => angularProfile_sub_le ε r _ _ ha)
  rw [integral_const_mul, integral_add hi₁ hi₂] at h
  exact h.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (integral_regularization_same_direction_sub_le hd ε ρ σ)
      (integral_sphere_linear_same_direction_sub_le hd r ρ σ))
    K.coe_nonneg).trans_eq (by ring))

def sphereAngularMean (ε : ℝ≥0) (r : Point d) (a : ℝ × ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ θ : UnitSphere d, angularProfile ε r a (ρ • (θ : Point d)) ∂sphereAverage d

theorem sphereAngularMean_sub_le (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) (ρ σ : ℝ)
    {a : ℝ × ℝ → ℝ} {K : ℝ≥0} (ha : LipschitzWith K a) :
    |sphereAngularMean ε r a ρ - sphereAngularMean ε r a σ| ≤
      K * (40 * ε + ‖r‖) * |ρ - σ| / Real.sqrt d := by
  have hi (t : ℝ) : Integrable (fun θ : UnitSphere d =>
      angularProfile ε r a (t • (θ : Point d))) (sphereAverage d) :=
    integrable_sphere_continuous ((continuous_angularProfile ε r ha.continuous).comp
      (continuous_subtype_val.const_smul t))
  rw [sphereAngularMean, sphereAngularMean, ← integral_sub (hi ρ) (hi σ)]
  have h := norm_integral_le_integral_norm (μ := sphereAverage d) (fun θ : UnitSphere d =>
    angularProfile ε r a (ρ • (θ : Point d)) -
      angularProfile ε r a (σ • (θ : Point d)))
  simp only [Real.norm_eq_abs] at h
  exact h.trans (integral_sphere_angularProfile_sub_le hd ε r ρ σ ha)

theorem lipschitz_sphereAngularMean (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) {a : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a) :
    LipschitzWith
      ⟨K * (40 * ε + ‖r‖) / Real.sqrt d, by positivity⟩
      (sphereAngularMean ε r a) := by
  apply LipschitzWith.of_dist_le_mul
  intro ρ σ
  change |sphereAngularMean ε r a ρ - sphereAngularMean ε r a σ| ≤
    (K * (40 * ε + ‖r‖) / Real.sqrt d) * |ρ - σ|
  convert sphereAngularMean_sub_le hd ε r ρ σ ha using 1
  ring

end HighDimensionalNeumannPolya
