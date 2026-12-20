module

public import HighDimensionalNeumannPolya.RawUniformTraceBudgets
public import HighDimensionalNeumannPolya.RescaledSmoothFourierBounds
public import HighDimensionalNeumannPolya.OriginalSmoothRelativeTrace

/-!
A single actual radial-tail constant for all original scalar rescalings.
The endpoint and retained traces are identified with the original functional.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_testFamily_rawRadialTraceTail {ι : Type*} (f : ι → ℝ → ℂ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hc : ∀ i, HasCompactSupport (deriv (f i)))
    (hj : ∀ i, f i 0 = 0 ∧ deriv (f i) 0 = 0 ∧ deriv (deriv (f i)) 0 = 0)
    (p q : ℝ≥0) (hp : ∀ i x, ‖deriv (f i) x‖ ≤ p)
    (hq : ∀ i x, ‖deriv (deriv (f i)) x‖ ≤ q)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hF : ∀ i, smoothTraceFourierConstant (f i) ≤ K)
    (hDF : ∀ i, smoothTraceFourierConstant (deriv (f i)) ≤ L)
    {a : ℝ} (ha : 0 < a) (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i d, 4 ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ R : ℝ, 1 ≤ R → a ≤ R →
          ‖rawUntruncatedRelativeSmoothTrace Ω ha τ hτ (f i) -
              rawRetainedRelativeSmoothTrace Ω ha R τ hτ (f i)‖ ≤
            C * Real.exp (-(fullWeightExponent 0 / 32) * R) * relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, hdecay⟩ :=
    uniformCutoffExponential_rawRelativeDerivative a ha τ p q f hK hL hF hDF
  have hη : 0 < fullWeightExponent 0 / 32 := div_pos (fullWeightExponent_pos 0) (by norm_num)
  have hden : 0 < 1 - Real.exp (-(fullWeightExponent 0 / 32)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη))
  refine ⟨C / (1 - Real.exp (-(fullWeightExponent 0 / 32))), div_nonneg hC hden.le, ?_⟩
  intro i d hd Ω hfinite hpos R hR haR
  obtain ⟨n, hn⟩ := exists_nat_ge ((d : ℝ) / 2)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hnR : (d : ℝ) / 2 ≤ expandingDyadicRadius R n :=
    hn.trans ((by linarith only [hR0] : (n : ℝ) ≤ R + n).trans (expandingDyadicRadius_ge_add hR n))
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have h := norm_dyadic_telescope_le (rawRetainedRelativeSmoothTrace Ω ha · τ hτ (f i))
    hC hB hη hR (fun k => by
      rw [expandingDyadicRadius_succ]
      have hk : R ≤ expandingDyadicRadius R k := expandingDyadicRadius_ge hR0 k
      exact (rawRelativeTrace_increment_bound (hf i) (hc i)
        (hj i).1 (hj i).2.1 (hj i).2.2 p (hp i) q (hq i)
          Ω hfinite hpos hd ha (hR.trans hk) (haR.trans hk) τ hτ).trans
            (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
              (hdecay i _ (hR0.trans hk))) hB)) n
  rw [rawRetainedRelativeSmoothTrace_stationary Ω ha hnR τ hτ (f i)] at h
  exact h.trans_eq (by ring)

theorem originalRescaledComplexTest_zero_jets {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : f 0 = 0)
    (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0) (κ : ℝ) :
    originalRescaledComplexTest f κ 0 = 0 ∧
      deriv (originalRescaledComplexTest f κ) 0 = 0 ∧
      deriv (deriv (originalRescaledComplexTest f κ)) 0 = 0 := by
  have h₀ := iteratedDeriv_originalRescaledComplexTest hf κ 0 0
  have h₁ := iteratedDeriv_originalRescaledComplexTest hf κ 0 1
  have h₂ := iteratedDeriv_originalRescaledComplexTest hf κ 0 2
  simp only [iteratedDeriv_zero, zero_div, hf₀, Complex.ofReal_zero] at h₀
  simp only [iteratedDeriv_one, zero_div, hf₁, Complex.ofReal_zero] at h₁
  simp only [iteratedDeriv_succ', iteratedDeriv_zero, zero_div, hf₂, Complex.ofReal_zero] at h₂
  exact ⟨h₀, h₁, h₂⟩

theorem rawRetainedRelativeSmoothTrace_original {d : ℕ} (Ω : Opens (Point d))
    {a : ℝ} (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℝ) (κ : ℝ) :
    rawRetainedRelativeSmoothTrace Ω ha R τ hτ (originalRescaledComplexTest f κ) =
      originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
        (rawRetainedClassicalValue a R) f κ := rfl

theorem rawUntruncatedRelativeSmoothTrace_original {d : ℕ} (Ω : Opens (Point d))
    {a : ℝ} (ha : 0 < a) (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℝ) (κ : ℝ) :
    rawUntruncatedRelativeSmoothTrace Ω ha τ hτ (originalRescaledComplexTest f κ) =
      originalTestRelativeTrace Ω (rawUntruncatedNumerator Ω ha τ hτ)
        (fun ξ => FrozenTrial.cutoffM a (shellX d 0 ξ)) f κ := rfl

theorem uniform_rawOriginalRescaled_radialTail {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 4 ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ κ : ℝ, δ ≤ κ → ∀ R : ℝ, 1 ≤ R → a ≤ R →
          ‖originalTestRelativeTrace Ω (rawUntruncatedNumerator Ω ha τ hτ)
              (fun ξ => FrozenTrial.cutoffM a (shellX d 0 ξ)) f κ -
            originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
              (rawRetainedClassicalValue a R) f κ‖ ≤
            C * Real.exp (-(fullWeightExponent 0 / 32) * R) * relativeHeatMass Ω hfinite := by
  obtain ⟨p, q, hpq⟩ := uniform_originalRescaled_derivative_bounds hf hc hδ
  let F := fun κ : {κ : ℝ // δ ≤ κ} => originalRescaledComplexTest f κ.val
  have hK := rescaledFourierBudget_nonneg f hδ 0
  have hL := rescaledFourierBudget_nonneg f hδ 1
  have hF (κ : {κ : ℝ // δ ≤ κ}) :
      smoothTraceFourierConstant (F κ) ≤ rescaledFourierBudget f δ 0 := by
    simpa only [F, iteratedDeriv_zero] using
      smoothTraceFourierConstant_originalRescaled_derivative_le hf hc hδ κ.property 0
  have hDF (κ : {κ : ℝ // δ ≤ κ}) :
      smoothTraceFourierConstant (deriv (F κ)) ≤ rescaledFourierBudget f δ 1 := by
    simpa only [F, iteratedDeriv_one] using
      smoothTraceFourierConstant_originalRescaled_derivative_le hf hc hδ κ.property 1
  obtain ⟨C, hC, htail⟩ := uniform_testFamily_rawRadialTraceTail F
    (fun κ => contDiff_originalRescaledComplexTest hf κ.val)
    (fun κ => hasCompactSupport_deriv_originalRescaledComplexTest hf hc (hδ.trans_le κ.property))
    (fun κ => originalRescaledComplexTest_zero_jets hf hf₀ hf₁ hf₂ κ.val)
    p q (fun κ x => (hpq κ.val κ.property x).1) (fun κ x => (hpq κ.val κ.property x).2)
    hK hL hF hDF ha τ hτ
  refine ⟨C, hC, ?_⟩
  intro d hd Ω hfinite hpos κ hκ R hR haR
  simpa only [F, rawUntruncatedRelativeSmoothTrace_original,
    rawRetainedRelativeSmoothTrace_original] using
      htail ⟨κ, hκ⟩ d hd Ω hfinite hpos R hR haR

end HighDimensionalNeumannPolya
