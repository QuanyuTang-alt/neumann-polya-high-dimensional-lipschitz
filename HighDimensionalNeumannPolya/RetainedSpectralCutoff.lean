module

public import HighDimensionalNeumannPolya.MarkedFunctionalCommutator
public import HighDimensionalNeumannPolya.CutoffPolynomialFourierApproximation
public import HighDimensionalNeumannPolya.RadialEndpointCutoff

/-!
A common scalar cutoff for the actual retained numerator and its classical
value. At fixed positive damping the interval depends only on the retained
radius, the lower denominator bound, and damping, never on the dimension
or the domain. On that interval functional calculus gives the original
test difference exactly.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ContDiff Polynomial

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem norm_threeWeightNumerator_le {P U V K L : H →L[ℂ] H}
    {u v k s : ℝ} (hnP : ‖P‖ ≤ 1)
    (hnU : ‖U‖ ≤ u) (hnV : ‖V‖ ≤ v) (hnK : ‖K‖ ≤ k) (hnL : ‖L‖ ≤ s) :
    ‖threeWeightNumerator P U V K L‖ ≤ v * u + u * v + u * k * u + s := by
  have hu : 0 ≤ u := (norm_nonneg _).trans hnU
  have hv : 0 ≤ v := (norm_nonneg _).trans hnV
  have hk : 0 ≤ k := (norm_nonneg _).trans hnK
  have h₁ : ‖V * P * U‖ ≤ v * u := by
    calc
      _ ≤ (‖V‖ * ‖P‖) * ‖U‖ :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (v * 1) * u := by gcongr
      _ = _ := by ring
  have h₂ : ‖U * P * V‖ ≤ u * v := by
    calc
      _ ≤ (‖U‖ * ‖P‖) * ‖V‖ :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (u * 1) * v := by gcongr
      _ = _ := by ring
  have h₃ : ‖U * P * K * P * U‖ ≤ u * k * u := by
    calc
      _ ≤ (((‖U‖ * ‖P‖) * ‖K‖) * ‖P‖) * ‖U‖ := by
        apply (norm_mul_le _ _).trans
        gcongr
        apply (norm_mul_le _ _).trans
        gcongr
        apply (norm_mul_le _ _).trans
        gcongr
        exact norm_mul_le _ _
      _ ≤ (((u * 1) * k) * 1) * u := by gcongr
      _ = _ := by ring
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) hnL))

open NeumannProduct (Point)
open ComplexNeumann

def fixedLowXDampedNormBound (δ R : ℝ) (τ : ℝ≥0) : ℝ :=
  fixedLowXReferenceNormBound δ R +
    fixedProductLowXBound δ R fixedLowXRootPowers *
      (2 / (τ : ℝ)) * fixedProductLowXBound δ R fixedLowXRootPowers

theorem fixedLowXDampedNormBound_nonneg {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (τ : ℝ≥0) :
    0 ≤ fixedLowXDampedNormBound δ R τ := by
  unfold fixedLowXDampedNormBound fixedLowXReferenceNormBound
  exact add_nonneg (add_nonneg (add_nonneg
    (fixedLowXProductBudget_nonneg hδ hR _) (fixedLowXProductBudget_nonneg hδ hR _))
      (fixedLowXProductBudget_nonneg hδ hR _))
    (mul_nonneg (mul_nonneg (fixedProductLowXBound_nonneg hδ hR _) (by positivity))
      (fixedProductLowXBound_nonneg hδ hR _))

variable {d : ℕ}

theorem norm_fixedLowXDampedNumerator_le (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ‖fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ‖ ≤
      fixedLowXDampedNormBound δ R τ := by
  let w := fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr
  have hw (z : FixedProductPowers) : ‖(w z).operator volume‖ ≤ fixedProductLowXBound δ R z :=
    fixedProductLowXSymbol_norm_le ε a ha δ t l R hδ hδt hl hR r hr z
  have hL : ‖fixedProductLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr
      fixedLowXRootPowers fixedLowXRootPowers τ hτ‖ ≤
      fixedProductLowXBound δ R fixedLowXRootPowers *
        (2 / (τ : ℝ)) * fixedProductLowXBound δ R fixedLowXRootPowers := by
    unfold fixedProductLowXDampedOperator
    calc
      _ ≤ (‖(w fixedLowXRootPowers).operator volume‖ *
          ‖dampedPositionOperator Ω τ hτ‖) * ‖(w fixedLowXRootPowers).operator volume‖ :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ _ := by
        exact mul_le_mul
          (mul_le_mul (hw fixedLowXRootPowers) (norm_dampedPositionOperator_le Ω hτ)
            (norm_nonneg _) (fixedProductLowXBound_nonneg hδ hR _))
          (hw fixedLowXRootPowers) (norm_nonneg _)
          (mul_nonneg (fixedProductLowXBound_nonneg hδ hR _) (by positivity))
  exact (norm_threeWeightNumerator_le (norm_positionProjection_le Ω)
    (hw fixedLowXRootPowers) (hw fixedLowXXRootPowers) (hw fixedLowXSquarePowers) hL).trans_eq
    (by
      simp only [fixedLowXDampedNormBound, fixedLowXReferenceNormBound,
        fixedLowXProductBudget, mul_one, mul_assoc])

theorem fixedLowXClassicalValue_abs_le (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (ξ : Point d) :
    |fixedLowXClassicalValue ε a t l R r ξ| ≤ fixedLowXReferenceNormBound δ R := by
  have h := (fixedLowXReferenceSymbol ε a ha δ t l R hδ hδt hl hR r hr).norm_le ξ
  rw [fixedLowXReferenceSymbol_value ε ha hδ hδt hl hR r hr, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h.trans_eq (by
    simp only [fixedLowXReferenceSymbol, boundedSymbolSub, boundedSymbolAdd,
      boundedSymbolMul, fixedProductLowXSymbol, NNReal.coe_add,
      fixedLowXReferenceNormBound, fixedLowXProductBudget, mul_one, mul_assoc]
    change fixedProductLowXBound δ R fixedLowXXRootPowers *
        fixedProductLowXBound δ R fixedLowXRootPowers +
      fixedProductLowXBound δ R fixedLowXRootPowers * fixedProductLowXBound δ R fixedLowXXRootPowers +
      fixedProductLowXBound δ R fixedLowXRootPowers * fixedProductLowXBound δ R fixedLowXSquarePowers *
        fixedProductLowXBound δ R fixedLowXRootPowers = _
    ring)

theorem fixedLowXClassicalValue_abs_le_damped (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (ξ : Point d) :
    |fixedLowXClassicalValue ε a t l R r ξ| ≤ fixedLowXDampedNormBound δ R τ :=
  (fixedLowXClassicalValue_abs_le ε ha hδ hδt hl hR r hr ξ).trans
    (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (fixedProductLowXBound_nonneg hδ hR _) (by positivity))
        (fixedProductLowXBound_nonneg hδ hR _)))

def spectralTestCutoff (M : ℝ≥0) : ℝ → ℂ :=
  fun x => (radialEndpointBump M x : ℂ)

theorem spectralTestCutoff_smooth (M : ℝ≥0) :
    ContDiff ℝ ∞ (spectralTestCutoff M) :=
  Complex.ofRealCLM.contDiff.comp (radialEndpointBump M).contDiff

theorem spectralTestCutoff_one (M : ℝ≥0) {x : ℝ} (hx : |x| ≤ M) :
    spectralTestCutoff M x = 1 := by
  have h := (radialEndpointBump M).one_of_mem_closedBall
    (x := x) (by
      change dist x 0 ≤ (M : ℝ) + 1
      rw [dist_zero_right, Real.norm_eq_abs]
      linarith only [hx])
  simp only [spectralTestCutoff, h, Complex.ofReal_one]

theorem spectralTestCutoff_support (M : ℝ≥0) :
    tsupport (spectralTestCutoff M) ⊆ Icc (-(M + 2 : ℝ)) (M + 2) := by
  have he : tsupport (spectralTestCutoff M) =
      tsupport (fun x => radialEndpointBump M x) := by
    unfold tsupport
    congr 1
    ext x
    simp only [Function.mem_support, spectralTestCutoff, ne_eq, Complex.ofReal_eq_zero]
  rw [he, (radialEndpointBump M).tsupport_eq]
  intro x hx
  change dist x 0 ≤ (M : ℝ) + 2 at hx
  rw [dist_zero_right, Real.norm_eq_abs] at hx
  exact abs_le.mp hx

theorem cfc_cutoffRescaledPolynomialError {f : ℝ → ℝ}
    (hf : Continuous f) (q : ℝ[X]) (κ : ℝ) (M : ℝ≥0)
    {A : FreeL2 d →L[ℂ] FreeL2 d} (hA : ‖A‖ ≤ M) :
    cfc (fun z : ℂ => cutoffRescaledPolynomialError (spectralTestCutoff M) f q κ z.re) A =
      cfc (fun z : ℂ => (rescaledRealTest (fun y => q.eval y) κ z.re : ℂ)) A -
        cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ)) A := by
  have hq : Continuous (fun z : ℂ => (rescaledRealTest (fun y => q.eval y) κ z.re : ℂ)) :=
    Complex.continuous_ofReal.comp (q.continuous.comp (Complex.continuous_re.div_const _))
  have hfc : Continuous (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.comp (Complex.continuous_re.div_const _))
  rw [← cfc_sub _ _ A hq.continuousOn hfc.continuousOn]
  apply cfc_congr
  intro z hz
  have hzA : ‖z‖ ≤ ‖A‖ :=
    (spectrum.norm_le_norm_mul_of_mem hz).trans
      ((mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg A)).trans_eq
        (mul_one _))
  have hM : |z.re| ≤ M :=
    (Complex.abs_re_le_norm z).trans (hzA.trans hA)
  simp only [cutoffRescaledPolynomialError, spectralTestCutoff_one M hM,
    one_mul, Complex.ofReal_sub]

theorem cutoffRescaledPolynomialError_classical (f : ℝ → ℝ) (q : ℝ[X])
    (κ : ℝ) (M : ℝ≥0) {x : ℝ} (hx : |x| ≤ M) :
    cutoffRescaledPolynomialError (spectralTestCutoff M) f q κ x =
      (rescaledRealTest (fun y => q.eval y) κ x : ℂ) - (rescaledRealTest f κ x : ℂ) := by
  simp only [cutoffRescaledPolynomialError, spectralTestCutoff_one M hx,
    one_mul, Complex.ofReal_sub]

end HighDimensionalNeumannPolya
