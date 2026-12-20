module

public import HighDimensionalNeumannPolya.AngularRadialMass
public import HighDimensionalNeumannPolya.EuclideanPolynomialWeight

/-!
Exact Fourier normalization of the full angularly restricted weight.
The integral uses actual physical momentum and genuine Euclidean volume.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def fullBandEuclideanWeight (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) (s : Finset (Fin d)) : Point d → ℝ :=
  (coordinateBand s (1 / 5)).indicator (fullEuclideanWeight ε N c t e)

def fullBandFrequencyWeight (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) (s : Finset (Fin d)) (ξ : Point d) : ℝ :=
  fullBandEuclideanWeight ε N c t e s (physicalMomentum ξ)

theorem measurable_fullBandEuclideanWeight (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) (s : Finset (Fin d)) :
    Measurable (fullBandEuclideanWeight ε N c t e s) :=
  (measurable_fullEuclideanWeight ε N c t e).indicator (measurableSet_coordinateBand s _)

theorem integrable_fullBandEuclideanWeight (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (s : Finset (Fin d)) :
    Integrable (fullBandEuclideanWeight ε N c t e s) :=
  (integrable_fullEuclideanWeight ε N c t hp e).indicator (measurableSet_coordinateBand s _)

theorem fullBandEuclideanWeight_sphere_mean (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) (s : Finset (Fin d)) (y : Point d) :
    (∫ θ : UnitSphere d, fullBandEuclideanWeight ε N c t e s
      (‖y‖ • (θ : Point d)) ∂sphereAverage d) =
      fullBandSphereEnvelope ε N c t e s ((d : ℝ) / 2 - ‖y‖ ^ 2) := by
  unfold fullBandSphereEnvelope
  rw [sub_sub_cancel, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg y),
    ← integral_indicator (measurableSet_sphereCoordinateBand s ‖y‖)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun θ => by
    have hm : ‖y‖ • (θ : Point d) ∈ coordinateBand s (1 / 5) ↔
        θ ∈ sphereCoordinateBand s ‖y‖ := by
      simp only [coordinateBand, sphereCoordinateBand, mem_ofPred_eq, PiLp.smul_apply,
        smul_eq_mul]
    dsimp only [fullBandEuclideanWeight]
    by_cases hθ : θ ∈ sphereCoordinateBand s ‖y‖
    · rw [indicator_of_mem (hm.mpr hθ), indicator_of_mem hθ]
      dsimp only [fullEuclideanWeight, fullSupportedSphereWeight]
      rw [norm_smul, mem_sphere_zero_iff_norm.mp θ.property, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]
    · rw [indicator_of_notMem (mt hm.mp hθ), indicator_of_notMem hθ]

theorem integral_fullBandFrequencyWeight_normalized (hd : 0 < d)
    (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (s : Finset (Fin d)) :
    (∫ ξ : Point d, fullBandFrequencyWeight ε N c t e s ξ) /
      weyl d 1 ((d : ℝ) / 2) =
        ∫ v : ℝ, fullBandRadialEnvelope ε N c t e s v := by
  have hE := integral_euclidean_sphereAverage hd (fullBandEuclideanWeight ε N c t e s)
    (measurable_fullBandEuclideanWeight ε N c t e s)
    (integrable_fullBandEuclideanWeight ε N c t hp e s)
  simp_rw [fullBandEuclideanWeight_sphere_mean ε N c t e s] at hE
  have h₁ := Measure.integral_comp_smul (volume : Measure (Point d))
    (fullBandEuclideanWeight ε N c t e s) (2 * Real.pi)
  have h₂ := Measure.integral_comp_smul (volume : Measure (Point d))
    (fun y => fullBandSphereEnvelope ε N c t e s ((d : ℝ) / 2 - ‖y‖ ^ 2))
    (2 * Real.pi)
  rw [hE] at h₁
  have heq : (∫ ξ : Point d, fullBandFrequencyWeight ε N c t e s ξ) =
      ∫ ξ : Point d, fullBandSphereEnvelope ε N c t e s (shellX d 0 ξ) := by
    simpa only [fullBandFrequencyWeight, physicalMomentum, shellX, add_zero]
      using h₁.trans h₂.symm
  rw [heq, integral_shellX_normalized hd 0]
  exact rfl

theorem normalized_fullBandFrequencyWeight_le (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {δ c t k : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (ht : 0 ≤ t) (hk : 0 < k)
    (hdecay : δ + c ≤ 1 / 4)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (s : Finset (Fin d))
    (hsmall : 1600 * (4 * (δ + 2 * c + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 4 * δ < 1 / 2) :
    (∫ ξ : Point d, fullBandFrequencyWeight ε N c t e s ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤
        angularRadialMassConstant ε N δ c t k * angularBandGain s.card +
          4 * polynomialEnvelopeConstant N δ c t * sphereJointMomentBound ε (δ + 2 * c) δ *
            Real.exp (-(d : ℝ) / 16) := by
  rw [integral_fullBandFrequencyWeight_normalized (by omega : 0 < d) ε N c t hp e s]
  exact integral_fullBandRadialEnvelope_le hd ε N hδ hc ht hk hdecay hp
    e he s hsmall hbsmall

theorem angularBandGain_le_exponential (n : ℕ) :
    angularBandGain n ≤ Real.sqrt 2 * Real.exp (-(n : ℝ) / 32) := by
  have hbase : (3 / 5 : ℝ) ≤ Real.exp (-1 / 16) := by
    linarith only [Real.add_one_le_exp (-1 / 16 : ℝ)]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 5) hbase n
  have he : Real.exp (-1 / 16 : ℝ) ^ n = Real.exp (-(n : ℝ) / 16) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he] at hpow
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le, ?_⟩
  have hs : (Real.sqrt 2 * Real.exp (-(n : ℝ) / 32)) ^ 2 =
      2 * Real.exp (-(n : ℝ) / 16) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      pow_two, ← Real.exp_add]
    congr 1
    congr 1
    ring
  rw [hs]
  exact mul_le_mul_of_nonneg_left hpow (by norm_num)

theorem normalized_fullBandFrequencyWeight_exponential (hd : 4 ≤ d)
    (ε : ℝ≥0) (N : ℕ) {δ c t k : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hk : 0 < k) (hdecay : δ + c ≤ 1 / 4)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (s : Finset (Fin d))
    (hsmall : 1600 * (4 * (δ + 2 * c + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 4 * δ < 1 / 2) :
    (∫ ξ : Point d, fullBandFrequencyWeight ε N c t e s ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤
        (Real.sqrt 2 * angularRadialMassConstant ε N δ c t k +
          4 * polynomialEnvelopeConstant N δ c t * sphereJointMomentBound ε (δ + 2 * c) δ) *
            Real.exp (-(s.card : ℝ) / 32) := by
  have hcard : s.card ≤ d := by
    simpa only [Fintype.card_fin] using s.card_le_univ
  have hcard' : (s.card : ℝ) ≤ d := by exact_mod_cast hcard
  have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hexp : Real.exp (-(d : ℝ) / 16) ≤ Real.exp (-(s.card : ℝ) / 32) :=
    Real.exp_le_exp.mpr (by linarith only [hcard', hd'])
  exact (normalized_fullBandFrequencyWeight_le hd ε N hδ hc ht hk hdecay hp
    e he s hsmall hbsmall).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (angularBandGain_le_exponential s.card)
        (angularRadialMassConstant_nonneg ε N hδ c t k))
      (mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg (by norm_num)
        (polynomialEnvelopeConstant_nonneg N hδ c t))
        (sphereJointMomentBound_nonneg ε _ _)))).trans_eq (by ring))

end HighDimensionalNeumannPolya
