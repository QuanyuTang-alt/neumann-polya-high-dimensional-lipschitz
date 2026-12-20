module

public import HighDimensionalNeumannPolya.CommonOriginalPolynomialApproximation
public import HighDimensionalNeumannPolya.FrozenScalarSourceTrace
public import HighDimensionalNeumannPolya.GaussianFrozenErrorWeight

/-!
The original polynomial-minus-smooth-test radial error is Gaussian
measurable and remains small after the manuscript's exponential weight.
The same test polynomial also controls the physical retained numerator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal ContDiff InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem continuous_fixedCfc_of_joint
    {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (F : X → ℂ → ℂ) (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x => cfc (F x) A) := by
  have hf (x : X) : Continuous (F x) :=
    hF.comp (continuous_const.prodMk continuous_id)
  let G : X → C(spectrum ℂ A, ℂ) := fun x =>
    ⟨fun z => F x z, (hf x).comp continuous_subtype_val⟩
  have hG : Continuous G := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  rw [cfc_apply_pi F A hA.isStarNormal (fun x => (hf x).continuousOn)]
  exact (cfcHom_continuous hA.isStarNormal).comp hG

variable {d : ℕ}

theorem continuous_originalPolynomialOperatorDifference (A : FreeL2 d →L[ℂ] FreeL2 d)
    (hA : IsSelfAdjoint A) {f : ℝ → ℝ} (hf : Continuous f) (q : ℝ[X])
    {κ : Point d → ℝ} (hκ : Continuous κ) (hκ₀ : ∀ y, κ y ≠ 0) :
    Continuous (fun y => originalPolynomialOperatorDifference A f q (κ y)) := by
  have hJ (g : ℝ → ℝ) (hg : Continuous g) :
      Continuous (fun z : Point d × ℂ =>
        (rescaledRealTest g (κ z.1) z.2.re : ℂ)) := by
    exact Complex.continuous_ofReal.comp (hg.comp
      ((Complex.continuous_re.comp continuous_snd).div
        ((hκ.comp continuous_fst).pow 2) (fun z => pow_ne_zero 2 (hκ₀ z.1))))
  exact (continuous_fixedCfc_of_joint A hA _ (hJ _ q.continuous)).sub
    (continuous_fixedCfc_of_joint A hA _ (hJ _ hf))

theorem originalPolynomialRelativeDifference_aestronglyMeasurable
    (Ω : Opens (Point d)) (A : FreeL2 d →L[ℂ] FreeL2 d) (hA : IsSelfAdjoint A)
    {b : Point d → ℝ} (hb : Continuous b) {f : ℝ → ℝ} (hf : Continuous f) (q : ℝ[X])
    {κ : Point d → ℝ} (hκ : Continuous κ) (hκ₀ : ∀ y, κ y ≠ 0)
    (μ : Measure (Point d))
    (hclass : ∀ y, IsTraceClass (originalPolynomialOperatorDifference A f q (κ y))) :
    AEStronglyMeasurable (fun y => originalPolynomialRelativeDifference Ω A b f q (κ y)) μ := by
  have hc := continuous_originalPolynomialOperatorDifference A hA hf q hκ hκ₀
  have hw : WeaklyMeasurableOperators
      (fun y => originalPolynomialOperatorDifference A f q (κ y)) := by
    intro u v
    exact (continuous_const.inner (hc.clm_apply continuous_const)).measurable
  have ht := hw.trace μ (Filter.Eventually.of_forall hclass)
  have hJ (g : ℝ → ℝ) (hg : Continuous g) :
      Continuous (fun z : Point d × Point d =>
        (rescaledRealTest g (κ z.1) (b z.2) : ℂ)) := by
    exact Complex.continuous_ofReal.comp (hg.comp
      ((hb.comp continuous_snd).div ((hκ.comp continuous_fst).pow 2)
        (fun z => pow_ne_zero 2 (hκ₀ z.1))))
  have hi : Measurable (fun y : Point d => ∫ ξ : Point d,
      (rescaledRealTest (fun x => q.eval x) (κ y) (b ξ) : ℂ) -
        (rescaledRealTest f (κ y) (b ξ) : ℂ)) :=
    ((hJ _ q.continuous).sub (hJ _ hf)).measurable.stronglyMeasurable.integral_prod_right'.measurable
  exact ht.sub (hi.aestronglyMeasurable.const_mul (domainVolume (Ω : Set (Point d)) : ℂ))

theorem continuous_gaussianFrozenDenominator (ε : ℝ≥0) (t : ℝ) (r : Point d) :
    Continuous (gaussianFrozenDenominator ε t r) := by
  have he : gaussianFrozenDenominator ε t r = fun y : Point d =>
      t + physicalRegularization ε y + 2 * ⟪y, r⟫_ℝ + ‖r‖ ^ 2 := by
    funext y
    rw [gaussianFrozenDenominator, frozenDSymbol, physicalMomentum_momentumToFrequency]
    rfl
  rw [he]
  exact ((continuous_const.add (contDiff_physicalRegularization ε (n := 1)).continuous).add
    (continuous_const.mul (continuous_id.inner continuous_const))).add continuous_const

theorem continuous_radialThreeWeightClassicalValue (v : ℝ) (u w k : CompactRadialProfile) :
    Continuous (radialThreeWeightClassicalValue (d := d) v u w k) := by
  unfold radialThreeWeightClassicalValue
  exact ((continuous_const.mul (u.smooth.continuous.comp (continuous_shellX d v))).mul
    (w.smooth.continuous.comp (continuous_shellX d v))).sub
      (((u.smooth.continuous.comp (continuous_shellX d v)).pow 2).mul
        (k.smooth.continuous.comp (continuous_shellX d v)))

set_option maxHeartbeats 1000000 in
theorem exists_commonOriginalPolynomial_Gaussian_weighted_approximation {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (ε : ℝ≥0) {a δ T R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (u w k : CompactRadialProfile) (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ d₀ : ℕ, ∀ η : ℝ, 0 < η → ∃ q : ℝ[X],
      (∀ n ≤ 4, iteratedDeriv n (fun x => q.eval x) 0 = iteratedDeriv n f 0) ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) →
      ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
      ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
        let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
        let A₀ := radialThreeWeightNumerator Ω 0 u w k τ hτ
        let error (y : Point d) := originalPolynomialRelativeDifference Ω A₀
          (radialThreeWeightClassicalValue 0 u w k) f q (gaussianFrozenDenominator ε t r y)
        (∀ κ : ℝ, δ ≤ κ →
          IsTraceClass (originalPolynomialOperatorDifference A f q κ) ∧
          ‖originalPolynomialRelativeDifference Ω A
            (fixedLowXClassicalValue ε a t l R r) f q κ‖ ≤ η * relativeHeatMass Ω hfinite) ∧
        AEStronglyMeasurable error (relativeGaussian d) ∧
        Integrable (fun y =>
          (Real.exp (t + regularization ε (momentumToFrequency y)) : ℂ) * error y)
          (relativeGaussian d) ∧
        ‖∫ y, (Real.exp (t + regularization ε (momentumToFrequency y)) : ℂ) * error y
          ∂relativeGaussian d‖ ≤ η * relativeHeatMass Ω hfinite := by
  obtain ⟨D, hD⟩ := exists_commonOriginalPolynomial_relativeTrace_approximation
    hf ε ha hδ hT hR u w k τ hτ
  refine ⟨max D 4, ?_⟩
  intro η hη
  obtain ⟨ζ, hζ, hG⟩ := exists_gaussianFrozenError_accuracy ε T hη
  let θ := min η ζ
  have hθ : 0 < θ := lt_min hη hζ
  obtain ⟨q, hq₀, hq⟩ := hD θ hθ
  refine ⟨q, hq₀, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  dsimp only
  have hdD : D ≤ d := (le_max_left D 4).trans hd
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have hp := hq d hdD Ω hfinite hpos
  have hκ : ∀ y, gaussianFrozenDenominator ε t r y ≠ 0 :=
    fun y => (hδ.trans_le (gaussianFrozenDenominator_ge ε hδt r hr y)).ne'
  have hm := originalPolynomialRelativeDifference_aestronglyMeasurable Ω
    (radialThreeWeightNumerator Ω 0 u w k τ hτ)
    (radialThreeWeightNumerator_selfAdjoint Ω 0 u w k τ hτ)
    (continuous_radialThreeWeightClassicalValue 0 u w k) hf.continuous q
    (continuous_gaussianFrozenDenominator ε t r) hκ (relativeGaussian d)
    (fun y => (hp.2 _ (gaussianFrozenDenominator_ge ε hδt r hr y)).1)
  have hg := hG d (relativeHeatMass Ω hfinite) hB t htT _ hm (fun y =>
    (hp.2 _ (gaussianFrozenDenominator_ge ε hδt r hr y)).2.trans
      (mul_le_mul_of_nonneg_right (min_le_right η ζ) hB))
  refine ⟨?_, hm, hg.1, hg.2⟩
  intro κ hδκ
  have hphysical := hp.1 κ hδκ t hδt htT l hl hl2 r hr
  exact ⟨hphysical.1, hphysical.2.trans
    (mul_le_mul_of_nonneg_right (min_le_left η ζ) hB)⟩

end HighDimensionalNeumannPolya
