module

public import HighDimensionalNeumannPolya.RawRescaledRadialTraceTail
public import HighDimensionalNeumannPolya.OriginalSmoothGaussianIntegrability

/-!
Measurability and weighted Gaussian integrability of the literal untruncated
raw original test. The exponential shift and denominator are unchanged.
The radial error is integrated only after its measurability is established.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def rawUntruncatedOriginalGaussianTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (r : Point d)
    (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℝ) : Point d → ℂ :=
  fun y => (Real.exp (t + physicalRegularization ε y) : ℂ) *
    originalTestRelativeTrace Ω (rawUntruncatedNumerator Ω ha τ hτ)
      (fun ξ => FrozenTrial.cutoffM a (shellX d 0 ξ)) f (gaussianFrozenDenominator ε t r y)

def rawRetainedOriginalGaussianTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a : ℝ} (ha : 0 < a) (R t : ℝ) (r : Point d)
    (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℝ) : Point d → ℂ :=
  fun y => (Real.exp (t + physicalRegularization ε y) : ℂ) *
    originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
      (rawRetainedClassicalValue a R) f (gaussianFrozenDenominator ε t r y)

theorem rawRetainedOriginal_test_isTraceClass {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R δ κ : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hδ : 0 < δ) (hκ : δ ≤ κ)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ))
      (rawRetainedNumerator Ω ha R τ hτ)) := by
  have hF := contDiff_originalRescaledComplexTest hf κ
  have hC := hasCompactSupport_deriv_originalRescaledComplexTest hf hc (hδ.trans_le hκ)
  have hj₀ : originalRescaledComplexTest f κ 0 = 0 := by
    simp only [originalRescaledComplexTest, complexifiedRealTest, rescaledRealTest,
      zero_div, hf₀, Complex.ofReal_zero]
  have hj₁ : deriv (originalRescaledComplexTest f κ) 0 = 0 := by
    have h := iteratedDeriv_originalRescaledComplexTest hf κ 0 1
    simpa only [iteratedDeriv_one, zero_div, hf₁, Complex.ofReal_zero] using h
  have h := smoothHilbertSchmidt_cfc_isTraceClass hF hC hj₀ hj₁
    (rawConvexDampedNumerator_selfAdjoint Ω ha R τ hτ 0)
    (rawConvexDampedNumerator_isHilbertSchmidt Ω hfinite hpos hd ha hR
      (by norm_num) (by norm_num) τ hτ)
  rw [rawConvexDampedNumerator_zero] at h
  exact h

theorem rawRetainedOriginal_relativeTrace_aestronglyMeasurable {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0) {a R δ t : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hδ : 0 < δ) (hδt : δ ≤ t) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (τ : ℝ≥0) (hτ : 0 < τ) :
    AEStronglyMeasurable (fun y => originalTestRelativeTrace Ω
      (rawRetainedNumerator Ω ha R τ hτ) (rawRetainedClassicalValue a R)
        f (gaussianFrozenDenominator ε t r y)) (relativeGaussian d) := by
  have hD := gaussianFrozenDenominator_ge ε hδt r hr
  have hA : IsSelfAdjoint (rawRetainedNumerator Ω ha R τ hτ) := by
    rw [← rawConvexDampedNumerator_zero]
    exact rawConvexDampedNumerator_selfAdjoint Ω ha R τ hτ 0
  have hb : Continuous (rawRetainedClassicalValue (d := d) a R) := by
    have he : radialThreeWeightClassicalValue (d := d) 0
        (rawRetainedRootProfile ha R) (rawRetainedXRootProfile ha R) (rawRetainedSquareProfile ha R) =
          rawRetainedClassicalValue a R := by
      funext ξ
      exact radialThreeWeightClassicalValue_eq_rawRetained ha R ξ
    have h := continuous_radialThreeWeightClassicalValue (d := d) 0
      (rawRetainedRootProfile ha R) (rawRetainedXRootProfile ha R) (rawRetainedSquareProfile ha R)
    exact he ▸ h
  exact originalTestRelativeTrace_aestronglyMeasurable Ω _ hA hb hf.continuous
    (continuous_gaussianFrozenDenominator ε t r)
    (fun y => (hδ.trans_le (hD y)).ne') (relativeGaussian d)
    (fun y => rawRetainedOriginal_test_isTraceClass hf hc hf₀ hf₁ Ω hfinite hpos
      hd ha hR hδ (hD y) τ hτ)

theorem rawUntruncatedOriginal_relativeTrace_aestronglyMeasurable {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0) {a δ t : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (τ : ℝ≥0) (hτ : 0 < τ) :
    AEStronglyMeasurable (fun y => originalTestRelativeTrace Ω
      (rawUntruncatedNumerator Ω ha τ hτ) (fun ξ => FrozenTrial.cutoffM a (shellX d 0 ξ))
        f (gaussianFrozenDenominator ε t r y)) (relativeGaussian d) := by
  have h := rawRetainedOriginal_relativeTrace_aestronglyMeasurable hf hc hf₀ hf₁
    Ω hfinite hpos hd ε ha (by positivity : 0 ≤ (d : ℝ) / 2) hδ hδt r hr τ hτ
  have hb : rawRetainedClassicalValue (d := d) a ((d : ℝ) / 2) =
      fun ξ => FrozenTrial.cutoffM a (shellX d 0 ξ) := by
    funext ξ
    exact rawRetainedClassicalValue_stationary a le_rfl ξ
  rw [rawRetainedNumerator_stationary Ω ha le_rfl, hb] at h
  exact h

theorem uniform_rawOriginalGaussian_weighted_radialError {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 4 ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, δ ≤ t → t ≤ T → ∀ r : Point d,
          (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
            ∀ R : ℝ, 1 ≤ R → a ≤ R →
              let F := rawUntruncatedOriginalGaussianTrace Ω ε ha t r τ hτ f
              let G := rawRetainedOriginalGaussianTrace Ω ε ha R t r τ hτ f
              Integrable (fun y => F y - G y) (relativeGaussian d) ∧
                ‖∫ y, F y - G y ∂relativeGaussian d‖ ≤
                  C * Real.exp (-(fullWeightExponent 0 / 32) * R) * relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, htail⟩ := uniform_rawOriginalRescaled_radialTail hf hc hf₀ hf₁ hf₂ ha hδ τ hτ
  refine ⟨C * Real.exp T * gaussianRegularizationExponentialConstant ε,
    mul_nonneg (mul_nonneg hC (Real.exp_pos _).le)
      (gaussianRegularizationExponentialConstant_pos ε).le, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT r hr R hR haR
  have hmU := rawUntruncatedOriginal_relativeTrace_aestronglyMeasurable hf hc hf₀ hf₁
    Ω hfinite hpos hd ε ha hδ hδt r hr τ hτ
  have hmR := rawRetainedOriginal_relativeTrace_aestronglyMeasurable hf hc hf₀ hf₁
    Ω hfinite hpos hd ε ha (zero_le_one.trans hR) hδ hδt r hr τ hτ
  have hD := gaussianFrozenDenominator_ge ε hδt r hr
  have h := gaussianFrozenError_weighted_integral_le ε htT
    (mul_nonneg hC (Real.exp_pos _).le) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (hmU.sub hmR)
    (fun y => htail d hd Ω hfinite hpos _ (hD y) R hR haR)
  dsimp only
  simp only [rawUntruncatedOriginalGaussianTrace, rawRetainedOriginalGaussianTrace,
    ← mul_sub, physicalRegularization] at h ⊢
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

theorem uniform_rawOriginalGaussian_integrable_radialTail {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, δ ≤ t → t ≤ T → ∀ r : Point d,
          (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
            ∀ R : ℝ, 1 ≤ R → a ≤ R →
              let F := rawUntruncatedOriginalGaussianTrace Ω ε ha t r τ hτ f
              let G := rawRetainedOriginalGaussianTrace Ω ε ha R t r τ hτ f
              Integrable F (relativeGaussian d) ∧ Integrable G (relativeGaussian d) ∧
                ‖(∫ y, F y ∂relativeGaussian d) - (∫ y, G y ∂relativeGaussian d)‖ ≤
                  C * Real.exp (-(fullWeightExponent 0 / 32) * R) * relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, htail⟩ := uniform_rawOriginalGaussian_weighted_radialError
    hf hc hf₀ hf₁ hf₂ ε ha hδ τ hτ (T := T)
  have hR₀ : 0 ≤ 1 + a := by positivity
  have hR₁ : 1 ≤ 1 + a := by linarith only [ha]
  have haR : a ≤ 1 + a := by linarith
  obtain ⟨DI, hDI⟩ := uniform_rawOriginalSmooth_Gaussian_weighted_integrable
    hf hf₀ hf₁ ε ha hδ hT hR₀ τ hτ
  refine ⟨C, hC, max 4 DI, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT r hr R hR haR'
  have hd4 := (le_max_left 4 DI).trans hd
  have hi₀ := (hDI d ((le_max_right 4 DI).trans hd) Ω hfinite hpos t hδt htT r hr).2
  have he₀ := (htail d hd4 Ω hfinite hpos t hδt htT r hr (1 + a) hR₁ haR).1
  have hiF : Integrable (rawUntruncatedOriginalGaussianTrace Ω ε ha t r τ hτ f)
      (relativeGaussian d) :=
    (he₀.add hi₀).congr (Filter.Eventually.of_forall fun y => by
      change _ - rawRetainedOriginalGaussianTrace Ω ε ha (1 + a) t r τ hτ f y +
        rawRetainedOriginalGaussianTrace Ω ε ha (1 + a) t r τ hτ f y = _
      ring)
  have he := htail d hd4 Ω hfinite hpos t hδt htT r hr R hR haR'
  dsimp only at he ⊢
  have hiG : Integrable (rawRetainedOriginalGaussianTrace Ω ε ha R t r τ hτ f)
      (relativeGaussian d) :=
    (hiF.sub he.1).congr (Filter.Eventually.of_forall fun y => by
      simp only [Pi.sub_apply]
      ring)
  refine ⟨hiF, hiG, ?_⟩
  rw [← integral_sub hiF hiG]
  exact he.2

end HighDimensionalNeumannPolya
