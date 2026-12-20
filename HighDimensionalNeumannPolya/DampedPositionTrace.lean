module

public import HighDimensionalNeumannPolya.NonnegativeDensityTrace

/-!
The literal damped position density has integral zero. Factorization
through its indicator and heat-average coefficients proves that every
L²-supported momentum sandwich of the actual damped operator is
trace class and has zero trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform ProbabilityTheory
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem positionIndicator_re_nonneg (Ω : Opens (Point d)) (x : Point d) :
    0 ≤ (positionIndicator Ω x).re := by
  by_cases hx : x ∈ (Ω : Set (Point d)) <;> simp [positionIndicator, hx]

theorem heatPositionIndicator_re_nonneg (Ω : Opens (Point d)) (τ : ℝ≥0) (x : Point d) :
    0 ≤ (heatPositionIndicator Ω τ x).re := by
  change 0 ≤ RCLike.re (∫ z, gaussianTranslatedIndicator Ω τ z x ∂stdGaussian (Point d))
  rw [← integral_re (integrable_gaussianTranslatedIndicator_at Ω τ x)]
  exact integral_nonneg fun z => positionIndicator_re_nonneg Ω _

theorem integral_heatPositionIndicator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (τ : ℝ≥0) :
    (∫ x, heatPositionIndicator Ω τ x) = ∫ x, positionIndicator Ω x := by
  have hswap : Integrable (fun p : Point d × Point d => gaussianTranslatedIndicator Ω τ p.2 p.1)
      (volume.prod (stdGaussian (Point d))) :=
    (integrable_gaussianTranslatedIndicator Ω hfinite τ).swap
  change (∫ x, ∫ z, gaussianTranslatedIndicator Ω τ z x ∂stdGaussian (Point d)) = _
  rw [integral_integral_swap hswap]
  have hi (z : Point d) :
      (∫ x, gaussianTranslatedIndicator Ω τ z x) = ∫ x, positionIndicator Ω x :=
    integral_add_right_eq_self (positionIndicator Ω) (heatDisplacement τ z)
  simp_rw [hi]
  rw [integral_const, probReal_univ, one_smul]

theorem integral_dampedPositionFunction (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (τ : ℝ≥0) :
    (∫ x, dampedPositionFunction Ω τ x) = 0 := by
  change (∫ x, ((τ : ℝ)⁻¹ : ℂ) *
    (positionIndicator Ω x - heatPositionIndicator Ω τ x)) = 0
  rw [integral_const_mul, integral_sub (integrable_positionIndicator Ω hfinite)
    (integrable_heatPositionIndicator Ω hfinite τ),
    integral_heatPositionIndicator Ω hfinite τ, sub_self, mul_zero]

theorem dampedPositionOperator_eq_heat_difference (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) :
    dampedPositionOperator Ω τ hτ = ((τ : ℝ)⁻¹ : ℂ) •
      (positionProjection Ω - fourierConjugateSymbol (heatPositionSymbol Ω τ)) := by
  have hspatial : (dampedPositionSymbol Ω τ hτ).operator volume =
      ((τ : ℝ)⁻¹ : ℂ) • (positionMultiplier Ω - (heatPositionSymbol Ω τ).operator volume) := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [(dampedPositionSymbol Ω τ hτ).operator_coeFn volume f,
      (positionSymbol Ω).operator_coeFn volume f,
      (heatPositionSymbol Ω τ).operator_coeFn volume f,
      Lp.coeFn_sub (positionMultiplier Ω f) ((heatPositionSymbol Ω τ).operator volume f),
      Lp.coeFn_smul ((τ : ℝ)⁻¹ : ℂ)
        (positionMultiplier Ω f - (heatPositionSymbol Ω τ).operator volume f)]
      with x hd hp hh hs hz
    change (dampedPositionSymbol Ω τ hτ).operator volume f x =
      (((τ : ℝ)⁻¹ : ℂ) •
        (positionMultiplier Ω f - (heatPositionSymbol Ω τ).operator volume f)) x
    rw [hd, hz]
    change dampedPositionFunction Ω τ x * f x =
      ((τ : ℝ)⁻¹ : ℂ) * (positionMultiplier Ω f -
        (heatPositionSymbol Ω τ).operator volume f) x
    rw [hs]
    change dampedPositionFunction Ω τ x * f x =
      ((τ : ℝ)⁻¹ : ℂ) * (positionMultiplier Ω f x -
        (heatPositionSymbol Ω τ).operator volume f x)
    change dampedPositionFunction Ω τ x * f x =
      ((τ : ℝ)⁻¹ : ℂ) * ((positionSymbol Ω).operator volume f x -
        (heatPositionSymbol Ω τ).operator volume f x)
    rw [hp, hh]
    change dampedPositionFunction Ω τ x * f x =
      ((τ : ℝ)⁻¹ : ℂ) *
        (positionIndicator Ω x * f x - heatPositionIndicator Ω τ x * f x)
    rw [dampedPositionFunction]
    ring
  apply ContinuousLinearMap.ext
  intro f
  change 𝓕 ((dampedPositionSymbol Ω τ hτ).operator volume (𝓕⁻ f)) =
    ((τ : ℝ)⁻¹ : ℂ) • (positionProjection Ω f -
      fourierConjugateSymbol (heatPositionSymbol Ω τ) f)
  rw [hspatial]
  change 𝓕 (((τ : ℝ)⁻¹ : ℂ) •
    (positionMultiplier Ω (𝓕⁻ f) - (heatPositionSymbol Ω τ).operator volume (𝓕⁻ f))) = _
  rw [fourier_smul, fourier_sub]
  rfl

theorem operatorTrace_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →L[ℂ] H} (hA : IsTraceClass A) (hB : IsTraceClass B) :
    operatorTrace (A - B) = operatorTrace A - operatorTrace B := by
  have hn : (-1 : ℂ) • B = -B := neg_one_smul ℂ B
  have ht := operatorTrace_smul hB (-1)
  rw [hn] at ht
  rw [sub_eq_add_neg, operatorTrace_add hA hB.neg, ht, neg_one_mul, sub_eq_add_neg]

theorem dampedPositionSandwich_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (m n : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume) (hn : MemLp n.symbol 2 volume) :
    IsTraceClass ((m.conjugate.operator volume).comp
      ((dampedPositionOperator Ω τ hτ).comp (n.operator volume))) ∧
    operatorTrace ((m.conjugate.operator volume).comp
      ((dampedPositionOperator Ω τ hτ).comp (n.operator volume))) = 0 := by
  have hP := nonnegativeDensity_fourierSandwich_trace (positionSymbol Ω) m n
    (integrable_positionIndicator Ω hfinite) (conj_positionIndicator Ω)
    (positionIndicator_re_nonneg Ω) hm hn
  have hH := nonnegativeDensity_fourierSandwich_trace (heatPositionSymbol Ω τ) m n
    (integrable_heatPositionIndicator Ω hfinite τ) (conj_heatPositionIndicator Ω τ)
    (heatPositionIndicator_re_nonneg Ω τ) hm hn
  have hproj : fourierConjugateSymbol (positionSymbol Ω) = positionProjection Ω := by
    apply ContinuousLinearMap.ext
    intro f
    rfl
  rw [hproj] at hP
  rw [dampedPositionOperator_eq_heat_difference Ω hτ, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub]
  refine ⟨(hP.1.sub hH.1).smul _, ?_⟩
  rw [operatorTrace_smul (hP.1.sub hH.1), operatorTrace_sub hP.1 hH.1, hP.2, hH.2]
  change ((τ : ℝ)⁻¹ : ℂ) * ((∫ x, positionIndicator Ω x) *
    (∫ ξ, (starRingEnd ℂ) (m.symbol ξ) * n.symbol ξ) -
      (∫ x, heatPositionIndicator Ω τ x) *
        (∫ ξ, (starRingEnd ℂ) (m.symbol ξ) * n.symbol ξ)) = 0
  rw [integral_heatPositionIndicator Ω hfinite τ, sub_self, mul_zero]

theorem supportedDampedOperator_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g) :
    IsTraceClass (supportedDampedOperator Ω hτ hf hg hsf hsg) ∧
      operatorTrace (supportedDampedOperator Ω hτ hf hg hsf hsg) = 0 := by
  have hmem (u : Point d → ℝ) (hu : ContDiff ℝ 1 u) (hs : PhysicalSupported ε t u) :
      MemLp (supportedPolynomialBoundedSymbol hu hs).symbol 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      (supportedPolynomialBoundedSymbol hu hs).measurable.aestronglyMeasurable).mpr
    apply boundedSymbol_norm_sq_integrable_of_support _
      (frozenFrequencyRadius ε ((d : ℝ) / 2) t)
    intro ξ hξ
    apply supportedPolynomialBoundedSymbol_supported hu hs ξ
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
  have ht := dampedPositionSandwich_trace_zero Ω hfinite hτ
    (supportedPolynomialBoundedSymbol hf hsf) (supportedPolynomialBoundedSymbol hg hsg)
    (hmem f hf hsf) (hmem g hg hsg)
  have hconj : (supportedPolynomialBoundedSymbol hf hsf).conjugate.operator volume =
      (supportedPolynomialBoundedSymbol hf hsf).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    exact Complex.conj_ofReal _
  rw [hconj] at ht
  exact ht

end HighDimensionalNeumannPolya
