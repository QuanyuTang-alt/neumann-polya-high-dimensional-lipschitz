module

public import HighDimensionalNeumannPolya.PrimarySplittingRowProducts
public import HighDimensionalNeumannPolya.QuantitativeSmoothFourier

/-!
Actual Fourier L1 bounds of the derivatives of the primary rotation
profiles. Their derivatives are smooth and compactly supported, so
their Fourier transforms are integrable. The bound is a single finite
constant, chosen before the dimension, coordinates, rows and momenta.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped FourierTransform ContDiff NNReal Topology

namespace HighDimensionalNeumannPolya

theorem primaryRotationProfile_low (k : PrimaryRotationKind) {u : ℝ}
    (hu : u ≤ 1 / 12) :
    primaryRotationProfile k u = primaryRotationProfile k 0 := by
  cases k <;> simp only [primaryRotationProfile, primaryAngularAngle_low hu,
    primaryAngularAngle_low (by norm_num : (0 : ℝ) ≤ 1 / 12)]

theorem primaryRotationProfile_high (k : PrimaryRotationKind) {u : ℝ}
    (hu : 1 / 8 ≤ u) :
    primaryRotationProfile k u = primaryRotationProfile k 1 := by
  cases k <;> simp only [primaryRotationProfile, primaryAngularAngle_high hu,
    primaryAngularAngle_high (by norm_num : (1 : ℝ) / 8 ≤ 1)]

def primaryRotationComplexProfile (k : PrimaryRotationKind) (u : ℝ) : ℂ :=
  primaryRotationProfile k u

theorem primaryRotationComplexProfile_contDiff (k : PrimaryRotationKind) :
    ContDiff ℝ ∞ (primaryRotationComplexProfile k) :=
  Complex.ofRealCLM.contDiff.comp (primaryRotationProfile_contDiff k)

theorem primaryRotationComplexProfile_deriv (k : PrimaryRotationKind) (u : ℝ) :
    deriv (primaryRotationComplexProfile k) u = ((deriv (primaryRotationProfile k) u : ℝ) : ℂ) :=
  (((primaryRotationProfile_contDiff k (n := 1)).differentiable
    (by norm_num) u).hasDerivAt.ofReal_comp).deriv

theorem deriv_hasCompactSupport_of_constant_sides
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (a b : ℝ) (v w : F)
    (hl : ∀ u ≤ a, f u = v) (hr : ∀ u, b ≤ u → f u = w) :
    HasCompactSupport (deriv f) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc a b))
  intro u hu
  by_cases hl' : u < a
  · have he : f =ᶠ[𝓝 u] fun _ => v := by
      filter_upwards [eventually_lt_nhds hl'] with x hx
      exact hl x hx.le
    rw [he.deriv_eq, deriv_const]
  · have hr' : b < u := by
      by_contra h
      exact hu ⟨le_of_not_gt hl', le_of_not_gt h⟩
    have he : f =ᶠ[𝓝 u] fun _ => w := by
      filter_upwards [eventually_gt_nhds hr'] with x hx
      exact hr x hx.le
    rw [he.deriv_eq, deriv_const]

theorem primaryRotationComplexProfile_deriv_hasCompactSupport (k : PrimaryRotationKind) :
    HasCompactSupport (deriv (primaryRotationComplexProfile k)) := by
  apply deriv_hasCompactSupport_of_constant_sides (1 / 12) (1 / 8)
    (primaryRotationComplexProfile k 0) (primaryRotationComplexProfile k 1)
  · intro u hu
    change (primaryRotationProfile k u : ℂ) = (primaryRotationProfile k 0 : ℂ)
    rw [primaryRotationProfile_low k hu]
  · intro u hu
    change (primaryRotationProfile k u : ℂ) = (primaryRotationProfile k 1 : ℂ)
    rw [primaryRotationProfile_high k hu]

def primaryRotationDerivativeSchwartz (k : PrimaryRotationKind) : SchwartzMap ℝ ℂ :=
  (primaryRotationComplexProfile_deriv_hasCompactSupport k).toSchwartzMap
    (contDiff_infty_iff_deriv.mp (primaryRotationComplexProfile_contDiff k)).2

theorem primaryRotationDerivative_fourier_integrable (k : PrimaryRotationKind) :
    Integrable (𝓕 (deriv (primaryRotationComplexProfile k))) :=
  (𝓕 (primaryRotationDerivativeSchwartz k) : SchwartzMap ℝ ℂ).integrable

theorem primaryRotationDerivative_angularFourier_integrable (k : PrimaryRotationKind) :
    Integrable (angularFourierTransform (deriv (primaryRotationComplexProfile k))) := by
  change Integrable (fun u => angularFourierTransform (deriv (primaryRotationComplexProfile k)) u)
  simp_rw [angularFourierTransform_eq_fourier]
  exact (primaryRotationDerivative_fourier_integrable k).comp_mul_left'
    (by positivity : (2 * Real.pi)⁻¹ ≠ 0)

def primaryRotationDerivativeFourierNorm (k : PrimaryRotationKind) : ℝ :=
  ∫ u : ℝ, ‖angularFourierTransform (deriv (primaryRotationComplexProfile k)) u‖

theorem primaryRotationDerivativeFourierNorm_nonneg (k : PrimaryRotationKind) :
    0 ≤ primaryRotationDerivativeFourierNorm k :=
  integral_nonneg fun _ => norm_nonneg _

def primaryRotationFourierBound : ℝ≥0 :=
  ⟨primaryRotationDerivativeFourierNorm .cosine +
      primaryRotationDerivativeFourierNorm .sine +
      primaryRotationDerivativeFourierNorm .negativeSine,
    add_nonneg (add_nonneg (primaryRotationDerivativeFourierNorm_nonneg .cosine)
      (primaryRotationDerivativeFourierNorm_nonneg .sine))
      (primaryRotationDerivativeFourierNorm_nonneg .negativeSine)⟩

theorem primaryRotationDerivativeFourierNorm_le (k : PrimaryRotationKind) :
    primaryRotationDerivativeFourierNorm k ≤ primaryRotationFourierBound := by
  change primaryRotationDerivativeFourierNorm k ≤
    primaryRotationDerivativeFourierNorm .cosine +
      primaryRotationDerivativeFourierNorm .sine +
      primaryRotationDerivativeFourierNorm .negativeSine
  have hc := primaryRotationDerivativeFourierNorm_nonneg .cosine
  have hs := primaryRotationDerivativeFourierNorm_nonneg .sine
  have hn := primaryRotationDerivativeFourierNorm_nonneg .negativeSine
  cases k <;> linarith only [hc, hs, hn]

theorem primaryRotationDerivativeFourierNorm_le_integrals (k : PrimaryRotationKind) :
    primaryRotationDerivativeFourierNorm k ≤ (2 * Real.pi) * Real.pi *
      ((∫ u : ℝ, ‖deriv (primaryRotationComplexProfile k) u‖) +
        (4 * Real.pi ^ 2)⁻¹ *
          ∫ u : ℝ, ‖iteratedDeriv 2 (deriv (primaryRotationComplexProfile k)) u‖) := by
  unfold primaryRotationDerivativeFourierNorm
  rw [angularFourierTransform_norm_integral]
  have h := compactSmooth_fourier_norm_integral_le
    (contDiff_infty_iff_deriv.mp (primaryRotationComplexProfile_contDiff k)).2
    (primaryRotationComplexProfile_deriv_hasCompactSupport k)
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by ring)

theorem primarySplittingMatrix_entry_product_with_fourier_bounds
    {d : ℕ} (qs : List (PrimaryAngularStep d)) (y : NeumannProduct.Point d)
    (i j : PrimarySlots qs.length) (h : primarySplittingMatrix qs y i j ≠ 0) :
    ∃ fs : List (PrimaryRotationFactor d),
      fs.length ≤ primaryRowStage qs.length i ∧
      primarySplittingMatrix qs y i j = primaryRotationProduct fs y ∧
      ∀ f ∈ fs, (∀ u, ‖primaryRotationProfile f.2 u‖ ≤ 1) ∧
        Integrable (angularFourierTransform (deriv (primaryRotationComplexProfile f.2))) ∧
        primaryRotationDerivativeFourierNorm f.2 ≤ primaryRotationFourierBound := by
  obtain ⟨fs, hlen, he⟩ := primarySplittingMatrix_entry_product_of_ne_zero qs y i j h
  refine ⟨fs, hlen, he, ?_⟩
  intro f _
  exact ⟨primaryRotationProfile_norm_le f.2,
    primaryRotationDerivative_angularFourier_integrable f.2,
    primaryRotationDerivativeFourierNorm_le f.2⟩

end HighDimensionalNeumannPolya
