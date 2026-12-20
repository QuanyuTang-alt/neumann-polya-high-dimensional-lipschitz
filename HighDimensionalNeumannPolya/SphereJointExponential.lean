module

public import HighDimensionalNeumannPolya.SphereExponential

/-!
Square-exponential bounds for any unit direction, jointly with the
actual coordinate regularization. The constants do not depend on the
dimension, radius, or direction when the radius squared is at most d.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem integral_sphere_inner_unit_comp_eq (u v : Point d)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (f : ℝ → ℝ) :
    (∫ θ : UnitSphere d, f ⟪(θ : Point d), u⟫_ℝ ∂sphereAverage d) =
      ∫ θ : UnitSphere d, f ⟪(θ : Point d), v⟫_ℝ ∂sphereAverage d := by
  let R : Point d ≃ₗᵢ[ℝ] Point d := (ℝ ∙ (u - v))ᗮ.reflection
  have hR : R u = v := Submodule.reflection_sub (hu.trans hv.symm)
  have he (θ : UnitSphere d) : f ⟪(θ : Point d), u⟫_ℝ =
      f ⟪(sphereRotation R θ : Point d), v⟫_ℝ := by
    rw [sphereRotation_apply, ← hR, R.inner_map_map]
  simp_rw [he]
  exact (sphereRotation_preserves_average R).integral_comp
    (sphereRotation R).measurableEmbedding
    (fun θ : UnitSphere d => f ⟪(θ : Point d), v⟫_ℝ)

theorem integral_sphere_exp_inner_sq_le (hd : 0 < d)
    (e : Point d) (he : ‖e‖ = 1) (ρ : ℝ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / 2) (hρ : ρ ^ 2 ≤ d) :
    (∫ θ : UnitSphere d, Real.exp (c * ⟪ρ • (θ : Point d), e⟫_ℝ ^ 2)
      ∂sphereAverage d) ≤ gaussianSquareIntegral c := by
  let i : Fin d := ⟨0, hd⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h := integral_sphere_inner_unit_comp_eq e (b i) he
    (b.orthonormal.norm_eq_one i) (fun x => Real.exp (c * (ρ * x) ^ 2))
  simp only [real_inner_smul_left]
  rw [h]
  simpa only [b, EuclideanSpace.inner_basisFun_real] using
    integral_sphere_exp_coordinate_sq_le hd i ρ hc0 hc hρ

theorem exp_add_le_exp_two_add (a b : ℝ) :
    Real.exp (a + b) ≤ Real.exp (2 * a) + Real.exp (2 * b) := by
  rw [Real.exp_add, show 2 * a = a + a by ring,
    show 2 * b = b + b by ring, Real.exp_add, Real.exp_add]
  nlinarith only [sq_nonneg (Real.exp a - Real.exp b),
    mul_nonneg (Real.exp_pos a).le (Real.exp_pos b).le]

def sphereRegularizationMomentBound (ε : ℝ≥0) (c : ℝ) : ℝ :=
  Real.exp (1600 * c * (ε : ℝ) ^ 2) *
    (1 + gaussianSquareIntegral (1600 * c * (ε : ℝ) ^ 2))

def sphereJointMomentBound (ε : ℝ≥0) (a b : ℝ) : ℝ :=
  sphereRegularizationMomentBound ε (2 * a) + gaussianSquareIntegral (2 * b)

theorem sphereJointMomentBound_nonneg (ε : ℝ≥0) (a b : ℝ) :
    0 ≤ sphereJointMomentBound ε a b := by
  unfold sphereJointMomentBound sphereRegularizationMomentBound
  exact add_nonneg
    (mul_nonneg (Real.exp_pos _).le (by
      linarith only [gaussianSquareIntegral_nonneg (1600 * (2 * a) * (ε : ℝ) ^ 2)]))
    (gaussianSquareIntegral_nonneg (2 * b))

theorem continuous_sphere_regularization (ε : ℝ≥0) (ρ : ℝ) :
    Continuous (fun θ : UnitSphere d => ComplexNeumann.regularization ε
      (momentumToFrequency (ρ • (θ : Point d)))) :=
  (ComplexNeumann.regularization_continuous ε).comp
    (momentumToFrequency_continuous.comp (continuous_subtype_val.const_smul ρ))

theorem integrable_sphere_joint_exp_sq (ε : ℝ≥0) (e : Point d) (ρ a b : ℝ) :
    Integrable (fun θ : UnitSphere d =>
      Real.exp (a * ComplexNeumann.regularization ε
          (momentumToFrequency (ρ • (θ : Point d))) ^ 2 +
        b * ⟪ρ • (θ : Point d), e⟫_ℝ ^ 2)) (sphereAverage d) := by
  apply integrable_sphere_continuous
  exact Real.continuous_exp.comp
    ((continuous_const.mul ((continuous_sphere_regularization ε ρ).pow 2)).add
      (continuous_const.mul (by fun_prop)))

theorem integral_sphere_joint_exp_sq_le (hd : 0 < d)
    (ε : ℝ≥0) (e : Point d) (he : ‖e‖ = 1) (ρ : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : 1600 * (2 * a) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * b < 1 / 2) (hρ : ρ ^ 2 ≤ d) :
    (∫ θ : UnitSphere d, Real.exp (a * ComplexNeumann.regularization ε
        (momentumToFrequency (ρ • (θ : Point d))) ^ 2 +
      b * ⟪ρ • (θ : Point d), e⟫_ℝ ^ 2) ∂sphereAverage d) ≤
        sphereJointMomentBound ε a b := by
  have hi₁ : Integrable (fun θ : UnitSphere d =>
      Real.exp ((2 * a) * ComplexNeumann.regularization ε
        (momentumToFrequency (ρ • (θ : Point d))) ^ 2)) (sphereAverage d) :=
    integrable_sphere_continuous (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_sphere_regularization ε ρ).pow 2)))
  have hi₂ : Integrable (fun θ : UnitSphere d =>
      Real.exp ((2 * b) * ⟪ρ • (θ : Point d), e⟫_ℝ ^ 2))
      (sphereAverage d) := integrable_sphere_continuous (by fun_prop)
  have h := integral_mono (integrable_sphere_joint_exp_sq ε e ρ a b)
    (hi₁.add hi₂) (fun θ => by
      have hm := exp_add_le_exp_two_add
        (a * ComplexNeumann.regularization ε
          (momentumToFrequency (ρ • (θ : Point d))) ^ 2)
        (b * ⟪ρ • (θ : Point d), e⟫_ℝ ^ 2)
      rw [← mul_assoc, ← mul_assoc] at hm
      exact hm)
  simp only [Pi.add_apply] at h
  rw [integral_add hi₁ hi₂] at h
  exact h.trans (add_le_add
    (integral_sphere_exp_regularization_sq_le hd ε ρ
      (mul_nonneg (by norm_num) ha) hsmall hρ)
    (integral_sphere_exp_inner_sq_le hd e he ρ
      (mul_nonneg (by norm_num) hb) hbsmall hρ))

end HighDimensionalNeumannPolya
