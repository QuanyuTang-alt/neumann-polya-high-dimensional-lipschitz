module

public import HighDimensionalNeumannPolya.OriginalPolynomialWordIdentification
public import HighDimensionalNeumannPolya.OriginalSmoothTraceClass

/-!
Individual original smooth free integrals and measurable original radial
relative traces. Polynomial-minus-smooth errors are identified with the
difference of the two genuine relative traces only after trace class
and free integrability have been established separately.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem hasCompactSupport_comp_zero {X β γ : Type*} [TopologicalSpace X]
    [Zero β] [Zero γ] {b : X → β} (hb : HasCompactSupport b)
    (g : β → γ) (hg : g 0 = 0) : HasCompactSupport (fun x => g (b x)) := by
  rw [hasCompactSupport_iff_eventuallyEq] at hb ⊢
  exact hb.mono fun x hx => by simp only [Pi.zero_apply, hx, hg]

theorem originalTest_free_integrable_of_compact {d : ℕ} {b : Point d → ℝ}
    (hb : Continuous b) (hbc : HasCompactSupport b) {f : ℝ → ℝ}
    (hf : Continuous f) (hf₀ : f 0 = 0) (κ : ℝ) :
    Integrable (fun ξ => (rescaledRealTest f κ (b ξ) : ℂ)) := by
  have hc : Continuous (fun ξ => (rescaledRealTest f κ (b ξ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.comp (hb.div_const _))
  have hs := hasCompactSupport_comp_zero hbc
    (fun x => (rescaledRealTest f κ x : ℂ))
    (by simp only [rescaledRealTest, zero_div, hf₀, Complex.ofReal_zero])
  exact hc.integrable_of_hasCompactSupport hs

variable {d : ℕ}

theorem fixedLowXClassicalValue_continuous (ε : ℝ≥0) {a t l R : ℝ}
    (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    Continuous (fixedLowXClassicalValue ε a t l R r) := by
  have hX := frozenXSymbol_continuous (d := d) ε ((d : ℝ) / 2) t
  have hk := (FrozenTrial.cutoffRoot_continuous a).comp hX
  have hi := frozenInverseSymbol_continuous ε ((d : ℝ) / 2) t l ht hl r hr
  have hρ : Continuous (fun ξ : Point d =>
      1 - Real.smoothTransition (frozenXSymbol ε ((d : ℝ) / 2) t ξ - R)) :=
    continuous_const.sub (Real.smoothTransition.continuous.comp (hX.sub continuous_const))
  change Continuous (fun ξ => 2 * frozenXSymbol ε ((d : ℝ) / 2) t ξ *
    frozenRootSymbol ε a t ξ ^ 2 * frozenInverseSymbol ε ((d : ℝ) / 2) t l r ξ ^ 2 *
    (1 - Real.smoothTransition (frozenXSymbol ε ((d : ℝ) / 2) t ξ - R)) ^ 2 -
    frozenRootSymbol ε a t ξ ^ 4 * frozenInverseSymbol ε ((d : ℝ) / 2) t l r ξ ^ 2 *
    (1 - Real.smoothTransition (frozenXSymbol ε ((d : ℝ) / 2) t ξ - R)) ^ 3)
  exact (((continuous_const.mul hX).mul (hk.pow 2)).mul (hi.pow 2)).mul (hρ.pow 2)
    |>.sub (((hk.pow 4).mul (hi.pow 2)).mul (hρ.pow 3))

theorem fixedLowXClassicalValue_compact (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (t l R : ℝ) (r : Point d) : HasCompactSupport (fixedLowXClassicalValue ε a t l R r) := by
  apply HasCompactSupport.intro
    (isCompact_closedBall (0 : Point d) (frozenFrequencyRadius ε ((d : ℝ) / 2) t))
  intro ξ hξ
  have hnorm : (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
  have hk := frozenRootSymbol_zero ha ε t ξ
    (frozenXSymbol_neg_outside ε ((d : ℝ) / 2) t ξ hnorm)
  simp only [fixedLowXClassicalValue, hk, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 4 ≠ 0), mul_zero, zero_mul, sub_self]

theorem fixedLowXClassical_originalTest_integrable (ε : ℝ≥0) {a t l R : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : f 0 = 0) (κ : ℝ) :
    Integrable (fun ξ => (rescaledRealTest f κ (fixedLowXClassicalValue ε a t l R r ξ) : ℂ)) :=
  originalTest_free_integrable_of_compact (fixedLowXClassicalValue_continuous ε ht hl r hr)
    (fixedLowXClassicalValue_compact ε ha t l R r) hf hf₀ κ

theorem radialThreeWeightClassicalValue_compact (v : ℝ) (u w k : CompactRadialProfile) :
    HasCompactSupport (radialThreeWeightClassicalValue (d := d) v u w k) := by
  have hu : HasCompactSupport (fun ξ : Point d => u.profile (shellX d v ξ)) := by
    have h := hasCompactSupport_comp_zero (u.momentumFunction_compact (d := d) v)
      Complex.re rfl
    exact h
  rw [hasCompactSupport_iff_eventuallyEq] at hu ⊢
  exact hu.mono fun ξ hξ => by
    change u.profile (shellX d v ξ) = 0 at hξ
    change radialThreeWeightClassicalValue v u w k ξ = 0
    simp only [radialThreeWeightClassicalValue, hξ, mul_zero, zero_mul,
      zero_pow (by decide : 2 ≠ 0), sub_self]

theorem radialThreeWeightClassical_originalTest_integrable (v : ℝ)
    (u w k : CompactRadialProfile) {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : f 0 = 0)
    (κ : ℝ) :
    Integrable (fun ξ : Point d =>
      (rescaledRealTest f κ (radialThreeWeightClassicalValue v u w k ξ) : ℂ)) :=
  originalTest_free_integrable_of_compact (continuous_radialThreeWeightClassicalValue v u w k)
    (radialThreeWeightClassicalValue_compact v u w k) hf hf₀ κ

theorem rawRetainedClassical_originalTest_integrable {a : ℝ}
    (ha : 0 < a) (R : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : f 0 = 0) (κ : ℝ) :
    Integrable (fun ξ : Point d =>
      (rescaledRealTest f κ (rawRetainedClassicalValue a R ξ) : ℂ)) := by
  simpa only [radialThreeWeightClassicalValue_eq_rawRetained] using
    radialThreeWeightClassical_originalTest_integrable (d := d) 0
      (rawRetainedRootProfile ha R) (rawRetainedXRootProfile ha R)
      (rawRetainedSquareProfile ha R) hf hf₀ κ

theorem originalTestRelativeTrace_polynomial_sub (Ω : Opens (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) (b : Point d → ℝ)
    (f : ℝ → ℝ) (q : ℝ[X]) (κ : ℝ)
    (htq : IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest q.eval κ z.re : ℂ)) A))
    (htf : IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ)) A))
    (hiq : Integrable (fun ξ => (rescaledRealTest q.eval κ (b ξ) : ℂ)))
    (hif : Integrable (fun ξ => (rescaledRealTest f κ (b ξ) : ℂ))) :
    originalTestRelativeTrace Ω A b q.eval κ - originalTestRelativeTrace Ω A b f κ =
      originalPolynomialRelativeDifference Ω A b f q κ := by
  unfold originalTestRelativeTrace originalPolynomialRelativeDifference originalPolynomialOperatorDifference
  rw [operatorTrace_sub htq htf, integral_sub hiq hif]
  ring

theorem originalTestRelativeTrace_aestronglyMeasurable
    (Ω : Opens (Point d)) (A : FreeL2 d →L[ℂ] FreeL2 d) (hA : IsSelfAdjoint A)
    {b : Point d → ℝ} (hb : Continuous b) {f : ℝ → ℝ} (hf : Continuous f)
    {κ : Point d → ℝ} (hκ : Continuous κ) (hκ₀ : ∀ y, κ y ≠ 0)
    (μ : Measure (Point d))
    (hclass : ∀ y, IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest f (κ y) z.re : ℂ)) A)) :
    AEStronglyMeasurable (fun y => originalTestRelativeTrace Ω A b f (κ y)) μ := by
  have hJ : Continuous (fun z : Point d × ℂ =>
      (rescaledRealTest f (κ z.1) z.2.re : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.comp
      ((Complex.continuous_re.comp continuous_snd).div
        ((hκ.comp continuous_fst).pow 2) (fun z => pow_ne_zero 2 (hκ₀ z.1))))
  have hc := continuous_fixedCfc_of_joint A hA
    (fun y z => (rescaledRealTest f (κ y) z.re : ℂ)) hJ
  have hw : WeaklyMeasurableOperators
      (fun y => cfc (fun z : ℂ => (rescaledRealTest f (κ y) z.re : ℂ)) A) := by
    intro u v
    exact (continuous_const.inner (hc.clm_apply continuous_const)).measurable
  have ht := hw.trace μ (Filter.Eventually.of_forall hclass)
  have hfree : Continuous (fun z : Point d × Point d =>
      (rescaledRealTest f (κ z.1) (b z.2) : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.comp
      ((hb.comp continuous_snd).div ((hκ.comp continuous_fst).pow 2)
        (fun z => pow_ne_zero 2 (hκ₀ z.1))))
  have hi : Measurable (fun y : Point d =>
      ∫ ξ : Point d, (rescaledRealTest f (κ y) (b ξ) : ℂ)) :=
    hfree.measurable.stronglyMeasurable.integral_prod_right'.measurable
  exact ht.sub (hi.aestronglyMeasurable.const_mul (domainVolume (Ω : Set (Point d)) : ℂ))

end HighDimensionalNeumannPolya
