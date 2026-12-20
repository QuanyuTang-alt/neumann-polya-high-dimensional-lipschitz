module

public import HighDimensionalNeumannPolya.RawUntruncatedDampingReplacement
public import HighDimensionalNeumannPolya.OriginalUntruncatedGaussianTrace

/-!
Original scalar rescalings and weighted Gaussian damping replacement.
The dimension threshold precedes every positive damping at most one.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_rawOriginalRescaled_damping_replacement {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 4 ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ κ : ℝ, δ ≤ κ → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ, τ ≤ 1 →
          let A := rawUntruncatedNumerator Ω ha τ hτ
          let Q := rawUntruncatedSquareNumerator Ω ha
          let b := fun ξ => FrozenTrial.cutoffM a (shellX d 0 ξ)
          IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ)) A) ∧
            IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ)) Q) ∧
            ‖originalTestRelativeTrace Ω Q b f κ - originalTestRelativeTrace Ω A b f κ‖ ≤
              (τ : ℝ) * C * relativeHeatMass Ω hfinite := by
  obtain ⟨p, q, hpq⟩ := uniform_originalRescaled_derivative_bounds hf hc hδ
  obtain ⟨C, hC, h⟩ := uniform_rawSmoothTrace_damping_replacement ha p
    (rescaledFourierBudget_nonneg f hδ 0)
  refine ⟨C, hC, ?_⟩
  intro d hd Ω hfinite hpos κ hκ τ hτ hτ1
  have hj := originalRescaledComplexTest_zero_jets hf hf₀ hf₁ hf₂ κ
  have hK : smoothTraceFourierConstant (originalRescaledComplexTest f κ) ≤
      rescaledFourierBudget f δ 0 := by
    simpa only [iteratedDeriv_zero] using
      smoothTraceFourierConstant_originalRescaled_derivative_le hf hc hδ hκ 0
  have hr := h d hd Ω hfinite hpos τ hτ hτ1 (originalRescaledComplexTest f κ)
    (contDiff_originalRescaledComplexTest hf κ)
    (hasCompactSupport_deriv_originalRescaledComplexTest hf hc (hδ.trans_le hκ))
    hj.1 hj.2.1 (fun x => (hpq κ hκ x).1) hK
  refine ⟨hr.1, hr.2.1, ?_⟩
  simpa only [originalTestRelativeTrace, originalRescaledComplexTest,
    complexifiedRealTest, sub_sub_sub_cancel_right] using hr.2.2

variable {d : ℕ}

def rawSquareOriginalGaussianTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (r : Point d) (f : ℝ → ℝ) : Point d → ℂ :=
  fun y => (Real.exp (t + physicalRegularization ε y) : ℂ) *
    originalTestRelativeTrace Ω (rawUntruncatedSquareNumerator Ω ha)
      (fun ξ => FrozenTrial.cutoffM a (shellX d 0 ξ)) f (gaussianFrozenDenominator ε t r y)

theorem rawSquareOriginal_relativeTrace_aestronglyMeasurable {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0) {a δ t : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    AEStronglyMeasurable (fun y => originalTestRelativeTrace Ω
      (rawUntruncatedSquareNumerator Ω ha) (fun ξ => FrozenTrial.cutoffM a (shellX d 0 ξ))
        f (gaussianFrozenDenominator ε t r y)) (relativeGaussian d) := by
  obtain ⟨_, _, h⟩ := uniform_rawOriginalRescaled_damping_replacement hf hc hf₀ hf₁ hf₂ ha hδ
  have hD := gaussianFrozenDenominator_ge ε hδt r hr
  have hx := continuous_shellX d 0
  have hk := (FrozenTrial.cutoffRoot_continuous a).comp hx
  have hb : Continuous (fun ξ : Point d => FrozenTrial.cutoffM a (shellX d 0 ξ)) := by
    unfold FrozenTrial.cutoffM FrozenTrial.cutoffH
    exact ((continuous_const.mul hx).mul (hk.pow 2)).sub ((hk.pow 2).pow 2)
  exact originalTestRelativeTrace_aestronglyMeasurable Ω _
    (rawUntruncatedSquareNumerator_selfAdjoint Ω ha) hb hf.continuous
    (continuous_gaussianFrozenDenominator ε t r)
    (fun y => (hδ.trans_le (hD y)).ne') (relativeGaussian d)
    (fun y => (h d hd Ω hfinite hpos _ (hD y) 1 (by norm_num) le_rfl).2.1)

theorem uniform_rawOriginalGaussian_weighted_dampingError {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 4 ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, δ ≤ t → t ≤ T → ∀ r : Point d,
          (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
            ∀ τ : ℝ≥0, ∀ hτ : 0 < τ, τ ≤ 1 →
              let F := rawSquareOriginalGaussianTrace Ω ε ha t r f
              let G := rawUntruncatedOriginalGaussianTrace Ω ε ha t r τ hτ f
              Integrable (fun y => F y - G y) (relativeGaussian d) ∧
                ‖∫ y, F y - G y ∂relativeGaussian d‖ ≤
                  (τ : ℝ) * C * relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, herror⟩ := uniform_rawOriginalRescaled_damping_replacement hf hc hf₀ hf₁ hf₂ ha hδ
  refine ⟨C * Real.exp T * gaussianRegularizationExponentialConstant ε,
    mul_nonneg (mul_nonneg hC (Real.exp_pos _).le)
      (gaussianRegularizationExponentialConstant_pos ε).le, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT r hr τ hτ hτ1
  have hmS := rawSquareOriginal_relativeTrace_aestronglyMeasurable hf hc hf₀ hf₁ hf₂
    Ω hfinite hpos hd ε ha hδ hδt r hr
  have hmD := rawUntruncatedOriginal_relativeTrace_aestronglyMeasurable hf hc hf₀ hf₁
    Ω hfinite hpos hd ε ha hδ hδt r hr τ hτ
  have hD := gaussianFrozenDenominator_ge ε hδt r hr
  have h := gaussianFrozenError_weighted_integral_le ε htT (mul_nonneg τ.coe_nonneg hC)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) (hmS.sub hmD)
    (fun y => (herror d hd Ω hfinite hpos _ (hD y) τ hτ hτ1).2.2)
  dsimp only
  simp only [rawSquareOriginalGaussianTrace, rawUntruncatedOriginalGaussianTrace,
    ← mul_sub, physicalRegularization] at h ⊢
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

theorem uniform_rawOriginalGaussian_average_damping_replacement {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, δ ≤ t → t ≤ T → ∀ r : Point d,
          (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
            ∀ τ : ℝ≥0, ∀ hτ : 0 < τ, τ ≤ 1 →
              let F := rawSquareOriginalGaussianTrace Ω ε ha t r f
              let G := rawUntruncatedOriginalGaussianTrace Ω ε ha t r τ hτ f
              Integrable F (relativeGaussian d) ∧ Integrable G (relativeGaussian d) ∧
                ‖(∫ y, F y ∂relativeGaussian d) - (∫ y, G y ∂relativeGaussian d)‖ ≤
                  (τ : ℝ) * C * relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, herror⟩ := uniform_rawOriginalGaussian_weighted_dampingError
    hf hc hf₀ hf₁ hf₂ ε ha hδ (T := T)
  obtain ⟨_, _, D, hbase⟩ := uniform_rawOriginalGaussian_integrable_radialTail
    hf hc hf₀ hf₁ hf₂ ε ha hδ hT 1 (by norm_num)
  refine ⟨C, hC, max 4 D, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT r hr τ hτ hτ1
  have hd4 := (le_max_left 4 D).trans hd
  have hi₁ := (hbase d ((le_max_right 4 D).trans hd) Ω hfinite hpos t hδt htT r hr
    (1 + a) (by linarith only [ha]) (by linarith)).1
  have he₁ := herror d hd4 Ω hfinite hpos t hδt htT r hr 1 (by norm_num) le_rfl
  have hiS : Integrable (rawSquareOriginalGaussianTrace Ω ε ha t r f) (relativeGaussian d) :=
    (he₁.1.add hi₁).congr (Filter.Eventually.of_forall fun y => by
      simp only [Pi.add_apply]
      change _ - rawUntruncatedOriginalGaussianTrace Ω ε ha t r 1 (by norm_num) f y +
        rawUntruncatedOriginalGaussianTrace Ω ε ha t r 1 (by norm_num) f y = _
      ring)
  have he := herror d hd4 Ω hfinite hpos t hδt htT r hr τ hτ hτ1
  have hiD : Integrable (rawUntruncatedOriginalGaussianTrace Ω ε ha t r τ hτ f)
      (relativeGaussian d) :=
    (hiS.sub he.1).congr (Filter.Eventually.of_forall fun y => by
      simp only [Pi.sub_apply]
      ring)
  refine ⟨hiS, hiD, ?_⟩
  rw [← integral_sub hiS hiD]
  exact he.2

end HighDimensionalNeumannPolya
