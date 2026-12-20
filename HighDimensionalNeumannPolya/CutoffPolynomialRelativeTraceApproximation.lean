module

public import HighDimensionalNeumannPolya.CutoffPolynomialFourierApproximation
public import HighDimensionalNeumannPolya.LowXRelativeTrace

/-!
The cutoff polynomial error is small for the actual retained relative
trace. One polynomial and one dimension threshold precede every domain,
rescaling, translation and positive damping time.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def fixedLowXSmallTestLinearConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) : ℝ :=
  fixedLowXTraceBudget ε a ha δ T R [fixedLowXXRootPowers, fixedLowXRootPowers] +
    fixedLowXTraceBudget ε a ha δ T R [fixedLowXRootPowers, fixedLowXXRootPowers] +
    fixedLowXTraceBudget ε a ha δ T R
      [fixedLowXRootPowers, fixedLowXSquarePowers, fixedLowXRootPowers] +
    fixedLowXDampedSingleTraceConstant ε a ha δ T fixedLowXRootPowers fixedLowXRootPowers

def fixedLowXSmallTestFourierConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) : ℝ :=
  43 * (2 * fixedLowXNumeratorDefectConstant ε a ha δ T R +
    fixedLowXReferenceCommutatorConstant ε a ha δ T R) ^ 2 +
    fixedLowXReferenceCommutatorConstant ε a ha δ T R ^ 2 +
    fixedLowXReferenceCommutatorConstant ε a ha δ T R *
      Real.sqrt (fixedLowXDampedPositionConstant ε a ha δ T fixedLowXRootPowers fixedLowXRootPowers)

def fixedLowXSmallTestTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) : ℝ :=
  fixedLowXSmallTestLinearConstant ε a ha δ T R +
    fixedLowXSmallTestFourierConstant ε a ha δ T R

theorem fixedLowXSmallTestTraceConstant_nonneg (ε : ℝ≥0) {a δ T R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    0 ≤ fixedLowXSmallTestTraceConstant ε a ha δ T R := by
  have hL : 0 ≤ fixedLowXSmallTestLinearConstant ε a ha δ T R :=
    add_nonneg (add_nonneg (add_nonneg
      (fixedLowXTraceBudget_nonneg ε a ha hδ hR _)
      (fixedLowXTraceBudget_nonneg ε a ha hδ hR _))
      (fixedLowXTraceBudget_nonneg ε a ha hδ hR _))
      (fixedLowXDampedSingleTraceConstant_nonneg ε ha hδ hT _ _)
  have hF : 0 ≤ fixedLowXSmallTestFourierConstant ε a ha δ T R :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (fixedLowXReferenceCommutatorConstant_nonneg ε a ha hδ hR)
        (Real.sqrt_nonneg _))
  exact add_nonneg hL hF

theorem fixedLowXRelativeTraceConstant_le_small_test (ε : ℝ≥0) {a δ T R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R) (f : ℝ → ℂ)
    (η : ℝ≥0) (hFourier : smoothTraceFourierConstant f ≤ η) :
    fixedLowXRelativeTraceConstant ε a ha δ T R η f ≤
      (η : ℝ) * fixedLowXSmallTestTraceConstant ε a ha δ T R := by
  have hF : 0 ≤ fixedLowXSmallTestFourierConstant ε a ha δ T R :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (fixedLowXReferenceCommutatorConstant_nonneg ε a ha hδ hR)
        (Real.sqrt_nonneg _))
  calc
    _ = (η : ℝ) * fixedLowXSmallTestLinearConstant ε a ha δ T R +
        smoothTraceFourierConstant f * fixedLowXSmallTestFourierConstant ε a ha δ T R := by
      unfold fixedLowXRelativeTraceConstant fixedLowXLinearTraceConstant
        fixedLowXSmallTestLinearConstant fixedLowXSmallTestFourierConstant
      ring
    _ ≤ (η : ℝ) * fixedLowXSmallTestLinearConstant ε a ha δ T R +
        (η : ℝ) * fixedLowXSmallTestFourierConstant ε a ha δ T R :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hFourier hF)
    _ = _ := by rw [fixedLowXSmallTestTraceConstant, mul_add]

set_option maxHeartbeats 800000 in
theorem exists_cutoffPolynomial_relativeTrace_approximation {f : ℝ → ℝ} {χ : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ)
    (ε : ℝ≥0) {a δ T R M η : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hM : 0 ≤ M) (hη : 0 < η) (hsupport : tsupport χ ⊆ Icc (-M) M) :
    ∃ q : ℝ[X], ∃ d₀ : ℕ,
      (∀ k ≤ 4, iteratedDeriv k (fun y => q.eval y) 0 = iteratedDeriv k f 0) ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
          0 < volume (Ω : Set (Point d)) →
          ∀ κ : ℝ, δ ≤ κ → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
            ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
              ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                  let e := cutoffRescaledPolynomialError χ f q κ
                  let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
                  IsTraceClass (cfc (fun z : ℂ => e z.re) A) ∧
                    ‖operatorTrace (cfc (fun z : ℂ => e z.re) A) -
                      (domainVolume (Ω : Set (Point d)) : ℂ) *
                        ∫ ξ, e (fixedLowXClassicalValue ε a t l R r ξ)‖ ≤
                          η * relativeHeatMass Ω hfinite := by
  let K := fixedLowXSmallTestTraceConstant ε a ha δ T R
  have hK : 0 ≤ K := fixedLowXSmallTestTraceConstant_nonneg ε ha hδ hT hR
  have hden : 0 < K + 1 := by linarith only [hK]
  let ζ := η / (K + 1)
  have hζ : 0 < ζ := div_pos hη hden
  obtain ⟨q, hq₀, hq⟩ := exists_cutoffPolynomial_small_fourier hf hχ hM hδ hζ hsupport
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨q, max D 4, hq₀, ?_⟩
  intro d hd Ω hfinite hpos κ hκ t hδt htT l hl hl2 r hr τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  obtain ⟨he, hcomp, he₀, he'₀, heC4, heFourier⟩ := hq κ hκ
  have hderiv (x : ℝ) : ‖deriv (cutoffRescaledPolynomialError χ f q κ) x‖ ≤ ζ := by
    simpa only [iteratedDeriv_one] using heC4 1 (by norm_num) x
  have h := fixedLowXDampedNumerator_relative_trace_bound he hcomp.deriv he₀ he'₀
    ⟨ζ, hζ.le⟩ hderiv Ω hfinite hpos hd4 ε ha hδ hδt htT hl hl2 hR hp r hr τ hτ
  have hsmall := fixedLowXRelativeTraceConstant_le_small_test (T := T) ε ha hδ hR
    (cutoffRescaledPolynomialError χ f q κ) ⟨ζ, hζ.le⟩ heFourier
  have hζK : ζ * K ≤ η := by
    calc
      _ ≤ ζ * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) hζ.le
      _ = η := div_mul_cancel₀ _ hden.ne'
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right
    (hsmall.trans hζK) (relativeHeatMass_nonneg Ω hfinite hpos hd4))⟩

end HighDimensionalNeumannPolya
