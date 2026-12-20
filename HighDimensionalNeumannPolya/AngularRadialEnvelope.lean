module

public import HighDimensionalNeumannPolya.WeightedAngularSphereBand
public import HighDimensionalNeumannPolya.PolynomialRadialMass

/-!
The full polynomial weight restricted to actual coordinate bands. The
angular gain and the negative-shell Gaussian decay are retained together
under the exact normalized radial density.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def angularBandGain (n : ℕ) : ℝ := Real.sqrt (2 * (3 / 5 : ℝ) ^ n)

theorem angularBandGain_nonneg (n : ℕ) : 0 ≤ angularBandGain n :=
  Real.sqrt_nonneg _

def fullBandSphereEnvelope (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) (s : Finset (Fin d)) (v : ℝ) : ℝ :=
  ∫ θ in sphereCoordinateBand s (Real.sqrt ((d : ℝ) / 2 - v)),
    fullSupportedSphereWeight ε N c v t e (Real.sqrt ((d : ℝ) / 2 - v)) θ
      ∂sphereAverage d

def fullBandRadialEnvelope (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) (s : Finset (Fin d)) (v : ℝ) : ℝ :=
  radialDensity ((d : ℝ) / 2) 0 v * fullBandSphereEnvelope ε N c t e s v

theorem fullBandSphereEnvelope_nonneg (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) (s : Finset (Fin d)) (v : ℝ) :
    0 ≤ fullBandSphereEnvelope ε N c t e s v :=
  integral_nonneg (fullSupportedSphereWeight_nonneg ε N c v t e _)

theorem fullBandRadialEnvelope_nonneg (hd : 0 < d) (ε : ℝ≥0) (N : ℕ)
    (c t : ℝ) (e : Point d) (s : Finset (Fin d)) (v : ℝ) :
    0 ≤ fullBandRadialEnvelope ε N c t e s v :=
  mul_nonneg (radialDensity_nonneg (by positivity : (0 : ℝ) < d / 2) v)
    (fullBandSphereEnvelope_nonneg ε N c t e s v)

theorem fullBandSphereEnvelope_le_full (ε : ℝ≥0) (N : ℕ)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (t : ℝ)
    (e : Point d) (s : Finset (Fin d)) (v : ℝ) :
    fullBandSphereEnvelope ε N c t e s v ≤ fullSourceSphereEnvelope ε N c t e v :=
  setIntegral_le_integral (integrable_fullSupportedSphereWeight ε N hδ hc v t e _)
    (Filter.Eventually.of_forall (fullSupportedSphereWeight_nonneg ε N c v t e _))

theorem fullBandRadialEnvelope_le_full (hd : 0 < d) (ε : ℝ≥0) (N : ℕ)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (t : ℝ)
    (e : Point d) (s : Finset (Fin d)) (v : ℝ) :
    fullBandRadialEnvelope ε N c t e s v ≤ fullModulatedRadialEnvelope ε N c t e v :=
  mul_le_mul_of_nonneg_left (fullBandSphereEnvelope_le_full ε N hδ hc t e s v)
    (radialDensity_nonneg (by positivity : (0 : ℝ) < d / 2) v)

theorem measurable_fullBandSphereEnvelope (ε : ℝ≥0) (N : ℕ)
    (c t : ℝ) (e : Point d) (s : Finset (Fin d)) :
    Measurable (fullBandSphereEnvelope ε N c t e s) := by
  classical
  let ρ : ℝ → ℝ := fun v => Real.sqrt ((d : ℝ) / 2 - v)
  have hρ : Continuous ρ := by dsimp only [ρ]; fun_prop
  have hy : Continuous (fun z : ℝ × UnitSphere d =>
      ρ z.1 • (z.2 : Point d)) := by dsimp only [ρ]; fun_prop
  have hg := (regularization_continuous ε).comp (momentumToFrequency_continuous.comp hy)
  have hz : Continuous (fun z : ℝ × UnitSphere d =>
      ⟪ρ z.1 • (z.2 : Point d), e⟫_ℝ) := hy.inner continuous_const
  have hf : Measurable (fun z : ℝ × UnitSphere d =>
      fullSupportedSphereWeight ε N c z.1 t e (ρ z.1) z.2) := by
    unfold fullSupportedSphereWeight fullSupportedWeight
    exact (((((continuous_const.add continuous_fst.abs).add hg).add hz.abs).pow N).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (((continuous_fst.add continuous_const).add hg).add (hg.pow 2))))).measurable.ite
      (measurableSet_le measurable_const
        (((continuous_fst.add continuous_const).add hg).measurable))
      measurable_const
  have hA : MeasurableSet {z : ℝ × UnitSphere d |
      z.2 ∈ sphereCoordinateBand s (ρ z.1)} := by
    change MeasurableSet {z : ℝ × UnitSphere d |
      ∀ i ∈ s, |ρ z.1 * (z.2 : Point d) i| ≤ 1 / 5}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ : i ∈ s =>
      measurableSet_le (by fun_prop) measurable_const
  have hfi : Measurable (fun z : ℝ × UnitSphere d =>
      if z.2 ∈ sphereCoordinateBand s (ρ z.1) then
        fullSupportedSphereWeight ε N c z.1 t e (ρ z.1) z.2 else (0 : ℝ)) :=
    hf.ite hA measurable_const
  have hm := (hfi.stronglyMeasurable.integral_prod_right'
    (ν := sphereAverage d)).measurable
  convert hm using 1
  funext v
  rw [fullBandSphereEnvelope, ← integral_indicator
    (measurableSet_sphereCoordinateBand s (ρ v))]
  rfl

theorem measurable_fullBandRadialEnvelope (hd : 2 ≤ d) (ε : ℝ≥0) (N : ℕ)
    (c t : ℝ) (e : Point d) (s : Finset (Fin d)) :
    Measurable (fullBandRadialEnvelope ε N c t e s) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact (measurable_radialDensity (by linarith only [hd']) 0).mul
    (measurable_fullBandSphereEnvelope ε N c t e s)

theorem fullBandSphereEnvelope_eq_zero_of_large_radius (ε : ℝ≥0) (N : ℕ)
    {δ c v t : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (hv : v < (d : ℝ) / 2)
    (hρ : (d : ℝ) < (Real.sqrt ((d : ℝ) / 2 - v)) ^ 2)
    (e : Point d) (s : Finset (Fin d)) :
    fullBandSphereEnvelope ε N c t e s v = 0 := by
  apply le_antisymm _ (fullBandSphereEnvelope_nonneg ε N c t e s v)
  have h := (fullBandSphereEnvelope_le_full ε N hδ hc t e s v).trans
    (fullSourceSphereEnvelope_le ε N hδ hc t e v)
  rw [sourceSphereEnvelope_eq_zero_of_large_radius ε hp hv hρ e, mul_zero] at h
  exact h

def angularNegativeRadialConstant (ε : ℝ≥0) (δ c t k : ℝ) : ℝ :=
  Real.exp (2 * k * t ^ 2) *
    Real.sqrt (sphereJointMomentBound ε (2 * (δ + 2 * c + 2 * k)) (2 * δ)) *
      Real.exp ((δ + 1) ^ 2 / (2 * k))

theorem angularNegativeRadialConstant_nonneg (ε : ℝ≥0) (δ c t k : ℝ) :
    0 ≤ angularNegativeRadialConstant ε δ c t k := by
  unfold angularNegativeRadialConstant
  positivity

theorem fullBandRadialEnvelope_positive_le (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {δ c v t : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hvhi : v ≤ (d : ℝ) / 4) (hdecay : δ + c ≤ 1 / 4)
    (e : Point d) (he : ‖e‖ = 1) (s : Finset (Fin d))
    (hsmall : 1600 * (4 * (δ + 2 * c)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 4 * δ < 1 / 2) :
    fullBandRadialEnvelope ε N c t e s v ≤
      polynomialEnvelopeConstant N δ c t *
        Real.sqrt (sphereJointMomentBound ε (2 * (δ + 2 * c)) (2 * δ)) *
          angularBandGain s.card * Real.exp (-v / 4) := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ2 := Real.sq_sqrt (by linarith only [hvhi, hd'] : 0 ≤ (d : ℝ) / 2 - v)
  have hρpos : 0 < Real.sqrt ((d : ℝ) / 2 - v) :=
    Real.sqrt_pos.mpr (by linarith only [hvhi, hd'])
  have hS := integral_fullSupportedSphereWeight_band_le (by omega : 0 < d)
    ε N hδ hc v t e he s hsmall hbsmall
    (by linarith only [hρ2, hvhi]) (by linarith only [hρ2, hv, hd']) hρpos
  have hD := radialDensity_le_exp (by linarith only [hd'] : (2 : ℝ) ≤ d / 2)
    (le_refl (0 : ℝ)) hv
  simp only [Real.exp_zero, one_mul] at hD
  have h := mul_le_mul hD hS (fullBandSphereEnvelope_nonneg ε N c t e s v)
    (Real.exp_pos _).le
  change fullBandRadialEnvelope ε N c t e s v ≤ _ at h
  have heq : Real.exp (-v / 2) *
      ((polynomialEnvelopeConstant N δ c t * Real.exp (δ * |v| + c * v)) *
        (Real.sqrt (sphereJointMomentBound ε (2 * (δ + 2 * c)) (2 * δ)) *
          Real.sqrt (2 * (3 / 5 : ℝ) ^ s.card))) =
      polynomialEnvelopeConstant N δ c t *
        Real.sqrt (sphereJointMomentBound ε (2 * (δ + 2 * c)) (2 * δ)) *
          angularBandGain s.card * Real.exp ((δ + c) * v - v / 2) := by
    rw [abs_of_nonneg hv]
    unfold angularBandGain
    rw [show (δ + c) * v - v / 2 = (δ * v + c * v) + (-v / 2) by ring]
    simp only [Real.exp_add]
    ring
  rw [heq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    have hm := mul_le_mul_of_nonneg_right hdecay hv
    linarith only [hm])) (by
      exact mul_nonneg (mul_nonneg (polynomialEnvelopeConstant_nonneg N hδ c t)
        (Real.sqrt_nonneg _)) (angularBandGain_nonneg _)))

theorem fullBandRadialEnvelope_negative_le (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {δ c v t k : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (hv : v ≤ 0)
    (ht : 0 ≤ t) (hk : 0 < k)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (s : Finset (Fin d))
    (hsmall : 1600 * (4 * (δ + 2 * c + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 4 * δ < 1 / 2) :
    fullBandRadialEnvelope ε N c t e s v ≤
      polynomialEnvelopeConstant N δ c t * angularBandGain s.card *
        angularNegativeRadialConstant ε δ c t k * Real.exp (-(k / 2) * v ^ 2) := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hρ : (Real.sqrt ((d : ℝ) / 2 - v)) ^ 2 ≤ d
  · have hρ2 := Real.sq_sqrt (by linarith only [hv, hd'] : 0 ≤ (d : ℝ) / 2 - v)
    have hρpos : 0 < Real.sqrt ((d : ℝ) / 2 - v) :=
      Real.sqrt_pos.mpr (by linarith only [hv, hd'])
    have hS := integral_fullSupportedSphereWeight_negative_band_le (by omega : 0 < d)
      ε N hδ hc hv ht hk.le e he s hsmall hbsmall
      (by linarith only [hρ2, hv, hd']) hρ hρpos
    have hD := radialDensity_le_exp_negative
      (by linarith only [hd'] : (2 : ℝ) ≤ d / 2) (le_refl (0 : ℝ)) hv
    rw [zero_sub] at hD
    have h := mul_le_mul hD hS (fullBandSphereEnvelope_nonneg ε N c t e s v)
      (Real.exp_pos _).le
    change fullBandRadialEnvelope ε N c t e s v ≤ _ at h
    have heq : Real.exp (-v) *
        ((polynomialEnvelopeConstant N δ c t * Real.exp (δ * |v| + c * v)) *
          (Real.exp (2 * k * t ^ 2 - k * v ^ 2) *
            (Real.sqrt (sphereJointMomentBound ε (2 * (δ + 2 * c + 2 * k)) (2 * δ)) *
              Real.sqrt (2 * (3 / 5 : ℝ) ^ s.card)))) =
        (polynomialEnvelopeConstant N δ c t * angularBandGain s.card *
          (Real.exp (2 * k * t ^ 2) *
            Real.sqrt (sphereJointMomentBound ε (2 * (δ + 2 * c + 2 * k)) (2 * δ)))) *
              Real.exp (-(δ + 1) * v + c * v - k * v ^ 2) := by
      rw [abs_of_nonpos hv]
      unfold angularBandGain
      rw [show -(δ + 1) * v + c * v - k * v ^ 2 =
        (-v) + (δ * (-v) + c * v) + (-k * v ^ 2) by ring,
        show 2 * k * t ^ 2 - k * v ^ 2 = 2 * k * t ^ 2 + (-k * v ^ 2) by ring]
      simp only [Real.exp_add]
      ring
    rw [heq] at h
    have hE : Real.exp (-(δ + 1) * v + c * v - k * v ^ 2) ≤
        Real.exp ((δ + 1) ^ 2 / (2 * k)) * Real.exp (-(k / 2) * v ^ 2) := by
      have hcv := mul_nonpos_of_nonneg_of_nonpos hc hv
      have hlin : Real.exp (-(δ + 1) * v - k * v ^ 2) ≤
          Real.exp ((δ + 1) ^ 2 / (2 * k)) * Real.exp (-(k / 2) * v ^ 2) := by
        convert exp_scaled_linear_gaussian_le (by positivity : 0 < 2 * k) (δ + 1) v
          using 1 <;> congr 2 <;> ring
      exact (Real.exp_le_exp.mpr (by linarith only [hcv])).trans hlin
    exact (h.trans (mul_le_mul_of_nonneg_left hE (by
      exact mul_nonneg (mul_nonneg (polynomialEnvelopeConstant_nonneg N hδ c t)
        (angularBandGain_nonneg _)) (mul_nonneg (Real.exp_pos _).le
          (Real.sqrt_nonneg _))))).trans_eq (by unfold angularNegativeRadialConstant; ring)
  · rw [fullBandRadialEnvelope, fullBandSphereEnvelope_eq_zero_of_large_radius ε N
      hδ hc hp (by linarith only [hv, hd']) (lt_of_not_ge hρ) e s, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (polynomialEnvelopeConstant_nonneg N hδ c t)
      (angularBandGain_nonneg _)) (angularNegativeRadialConstant_nonneg ε δ c t k))
      (Real.exp_pos _).le

end HighDimensionalNeumannPolya
