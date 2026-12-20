module

public import HighDimensionalNeumannPolya.BandLimitedTrial
public import HighDimensionalNeumannPolya.FourierIdentification

/-!
The band-limited frequency space and its actual linear trial map. The
unitary Fourier transform is identified with the integral representative,
so linearity is proved in the weak Sobolev graph, not postulated.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def frequencySpace (R : ℝ≥0) : Submodule ℂ (FreeL2 d) where
  carrier := {f | HasFrequencySupport R f}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 volume] with ξ hξ _
    exact hξ
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg, Lp.coeFn_add f g] with ξ hf hg ha hξ
    rw [ha, Pi.add_apply, hf hξ, hg hξ, add_zero]
  smul_mem' := by
    intro c f hf
    filter_upwards [hf, Lp.coeFn_smul c f] with ξ hf hs hξ
    rw [hs, Pi.smul_apply, hf hξ, smul_zero]

theorem frequencySpace_hasSupport {R : ℝ≥0}
    (f : frequencySpace (d := d) R) : HasFrequencySupport R f.val := f.property

theorem frequencyTrial_value_L2_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) :
    value Ω (frequencyTrial Ω hfinite f hf) =ᵐ[volume.restrict (Ω : Set (Point d))]
      (𝓕⁻ f : FreeL2 d) :=
  (frequencyTrial_value_coeFn Ω hfinite f hf).trans
    (Filter.EventuallyEq.symm
      (ae_restrict_of_ae (s := (Ω : Set (Point d)))
        (inverseFourierL2_ae_eq_integral f (frequency_integrable hf))))

/-- The actual linear inverse Fourier trial map. -/
def frequencyTrialLinear (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) :
    frequencySpace (d := d) R →ₗ[ℂ] Sobolev Ω where
  toFun f := frequencyTrial Ω hfinite f.val (frequencySpace_hasSupport f)
  map_add' f g := by
    apply value_injective Ω
    rw [map_add]
    apply Lp.ext
    filter_upwards [frequencyTrial_value_L2_coeFn Ω hfinite (f + g).val
        (frequencySpace_hasSupport (f + g)),
      frequencyTrial_value_L2_coeFn Ω hfinite f.val (frequencySpace_hasSupport f),
      frequencyTrial_value_L2_coeFn Ω hfinite g.val (frequencySpace_hasSupport g),
      Lp.coeFn_add (value Ω (frequencyTrial Ω hfinite f.val (frequencySpace_hasSupport f)))
        (value Ω (frequencyTrial Ω hfinite g.val (frequencySpace_hasSupport g))),
      ae_restrict_of_ae (Lp.coeFn_add (𝓕⁻ f.val) (𝓕⁻ g.val))]
      with x hfg hf hg ha hi
    rw [hfg, ha, Pi.add_apply, hf, hg]
    change (𝓕⁻ (f.val + g.val) : FreeL2 d) x = _
    rw [fourierInv_add, hi]
    rfl
  map_smul' c f := by
    apply value_injective Ω
    rw [map_smul]
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [frequencyTrial_value_L2_coeFn Ω hfinite (c • f).val
        (frequencySpace_hasSupport (c • f)),
      frequencyTrial_value_L2_coeFn Ω hfinite f.val (frequencySpace_hasSupport f),
      Lp.coeFn_smul c (value Ω (frequencyTrial Ω hfinite f.val (frequencySpace_hasSupport f))),
      ae_restrict_of_ae (Lp.coeFn_smul c (𝓕⁻ f.val))] with x hcf hf hs hi
    rw [hcf, hs, Pi.smul_apply, hf]
    change (𝓕⁻ (c • f.val) : FreeL2 d) x = _
    rw [fourierInv_smul, hi]
    rfl

def coordinateAmplitude (i : Fin d) (f : FreeL2 d) (ξ : Point d) : ℂ :=
  (2 * Real.pi * Complex.I * (ξ i : ℂ)) * f ξ

theorem norm_coordinateAmplitude_le (i : Fin d) (f : FreeL2 d) (ξ : Point d) :
    ‖coordinateAmplitude i f ξ‖ ≤ 2 * Real.pi * ‖ξ‖ * ‖f ξ‖ := by
  simp only [coordinateAmplitude, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_two, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  gcongr
  exact PiLp.norm_apply_le ξ i

theorem coordinateAmplitude_memLp {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (i : Fin d) :
    MemLp (coordinateAmplitude i f) 2 volume := by
  apply (Lp.memLp f).of_le_mul (c := 2 * Real.pi * R)
  · exact (by
      have hc : Continuous (fun ξ : Point d =>
          (2 * Real.pi * Complex.I * (ξ i : ℂ))) := by fun_prop
      exact hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  · filter_upwards [hf] with ξ hξ
    by_cases hn : (R : ℝ) < ‖ξ‖
    · simp [coordinateAmplitude, hξ hn]
    · exact (norm_coordinateAmplitude_le i f ξ).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_of_not_gt hn) (by positivity)) (norm_nonneg _))

def coordinateMultiplier {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (i : Fin d) : FreeL2 d :=
  (coordinateAmplitude_memLp hf i).toLp _

theorem coordinateMultiplier_coeFn {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (i : Fin d) :
    coordinateMultiplier hf i =ᵐ[volume] coordinateAmplitude i f :=
  (coordinateAmplitude_memLp hf i).coeFn_toLp

theorem coordinateMultiplier_support {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (i : Fin d) :
    HasFrequencySupport R (coordinateMultiplier hf i) := by
  filter_upwards [hf, coordinateMultiplier_coeFn hf i] with ξ hξ hm hn
  rw [hm, coordinateAmplitude, hξ hn, mul_zero]

theorem norm_coordinateMultiplier_le {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (i : Fin d) :
    ‖coordinateMultiplier hf i‖ ≤ (2 * Real.pi * R) * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf, coordinateMultiplier_coeFn hf i] with ξ hξ hm
  rw [hm]
  by_cases hn : (R : ℝ) < ‖ξ‖
  · simp [coordinateAmplitude, hξ hn]
  · exact (norm_coordinateAmplitude_le i f ξ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_of_not_gt hn) (by positivity)) (norm_nonneg _))

theorem coordinateDeriv_inverseFourier_eq {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (i : Fin d) :
    coordinateDeriv (𝓕⁻ (f : Point d → ℂ)) i =
      𝓕⁻ (coordinateAmplitude i f) := by
  have hm : Integrable (fun ξ : Point d => ‖ξ‖ * ‖f ξ‖) := by
    simpa only [pow_one] using frequency_moment_integrable hf 1
  have hder : Integrable
      (VectorFourier.fourierSMulRight (inverseFourierBilinear d)
        (f : Point d → ℂ)) := by
    apply (hm.const_mul (2 * Real.pi * ‖inverseFourierBilinear d‖)).mono'
      (Lp.aestronglyMeasurable f).fourierSMulRight
    exact Filter.Eventually.of_forall fun ξ =>
      (VectorFourier.norm_fourierSMulRight_le (inverseFourierBilinear d)
        (f : Point d → ℂ) ξ).trans_eq (by ring)
  ext x
  rw [coordinateDeriv, (hasFDerivAt_inverseFourier hf x).fderiv,
    Real.fourierIntegral_continuousLinearMap_apply' hder]
  change VectorFourier.fourierIntegral Real.fourierChar volume
    (inverseFourierBilinear d).toLinearMap₁₂
    (fun ξ => VectorFourier.fourierSMulRight (inverseFourierBilinear d)
      (f : Point d → ℂ) ξ (EuclideanSpace.single i 1)) x = _
  have ha :
      (fun ξ => VectorFourier.fourierSMulRight (inverseFourierBilinear d)
        (f : Point d → ℂ) ξ (EuclideanSpace.single i 1)) =
      coordinateAmplitude i f := by
    ext ξ
    have hei : (innerSL ℝ ξ) (EuclideanSpace.single i 1) = ξ i := by
      change ⟪ξ, EuclideanSpace.single i 1⟫_ℝ = ξ i
      simp [EuclideanSpace.inner_single_right]
    simp only [VectorFourier.fourierSMulRight_apply, inverseFourierBilinear,
      neg_apply, hei, Complex.real_smul, smul_eq_mul,
      coordinateAmplitude]
    push_cast
    ring
  rw [ha]
  rfl

theorem frequencyTrial_gradient_L2_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) (i : Fin d) :
    gradient Ω (frequencyTrial Ω hfinite f hf) i =ᵐ[volume.restrict (Ω : Set (Point d))]
      (𝓕⁻ (coordinateMultiplier hf i) : FreeL2 d) := by
  have hi := inverseFourierL2_ae_eq_integral (coordinateMultiplier hf i)
    (frequency_integrable (coordinateMultiplier_support hf i))
  have he :
      𝓕⁻ (coordinateMultiplier hf i : Point d → ℂ) =
        coordinateDeriv (𝓕⁻ (f : Point d → ℂ)) i := by
    rw [coordinateDeriv_inverseFourier_eq hf i]
    ext x
    exact Real.fourierInv_congr_ae (coordinateMultiplier_coeFn hf i) x
  rw [he] at hi
  exact (frequencyTrial_gradient_coeFn Ω hfinite f hf i).trans
    (Filter.EventuallyEq.symm (ae_restrict_of_ae (s := (Ω : Set (Point d))) hi))

end HighDimensionalNeumannPolya.ComplexNeumann
