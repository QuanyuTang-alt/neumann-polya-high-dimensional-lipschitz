module

public import HighDimensionalNeumannPolya.ConvexExponentialBudgets
public import HighDimensionalNeumannPolya.ConvexSmoothComparison

/-!
The actual product of the smooth comparison error and the numerator
variation error is trace class and exponentially small on the relative
heat scale. Its scalar constant is independent of the dimension, domain
and interpolation parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def convexSmoothDefectConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T R : ℝ)
    (f : ℝ → ℂ) : ℝ :=
  (3 * (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖)) *
    (2 * fixedLowXNumeratorDefectConstant ε a ha δ T (2 * R) +
      fixedLowXReferenceCommutatorConstant ε a ha δ T (2 * R))

theorem cutoffPolynomial_convexSmoothDefect (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (f : ℝ → ℂ) :
    CutoffPolynomialBound (fun R => convexSmoothDefectConstant ε a ha δ T R f) :=
  (CutoffPolynomialBound.const _).mul
    (((CutoffPolynomialBound.const 2).mul
      (cutoffPolynomial_numeratorDefect ε a ha δ T).double).add
        (cutoffPolynomial_referenceCommutator ε a ha δ T).double)

theorem cutoffExponential_convexSmoothVariation (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent ε / 32)
      (fun R => convexVariationDefectConstant ε a ha δ T R *
        convexSmoothDefectConstant ε a ha δ T R f) := by
  have h := (cutoffExponential_convexVariation ε a ha δ T).mul_polynomial
    (cutoffPolynomial_convexSmoothDefect ε a ha δ T f)
    (show 0 < fullWeightExponent ε / 16 from div_pos (fullWeightExponent_pos ε) (by norm_num))
  simpa only [show fullWeightExponent ε / 16 / 2 = fullWeightExponent ε / 32 by ring] using h

variable {d : ℕ}

theorem convexSmoothVariation_product_trace_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let hR0 : 0 ≤ R := (by linarith)
    let P := positionProjection Ω
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s
    let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr s
    let A' := convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s
    let b' := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume
    let E := cfc (fun z : ℂ => f z.re) A - cfc (fun z : ℂ => f z.re) b * P
    let E' := A' - b' * P
    IsTraceClass (E * E') ∧ ‖operatorTrace (E * E')‖ ≤
      (convexVariationDefectConstant ε a ha δ T R *
        convexSmoothDefectConstant ε a ha δ T R f) * relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := by linarith
  have hE := convexDampedNumerator_smooth_control hf hcomp hf₀ Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR0 hs hs1 hp r hr τ hτ
  have hE' := convexNumeratorVariation_defect_control Ω hfinite hpos hd ε ha hδ hδt htT hl hl2
    hR hs hs1 hp r hr τ hτ
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  dsimp only
  have hclass := hilbertSchmidt_mul_isTraceClass hE.1 hE'.1
  refine ⟨hclass, ?_⟩
  apply (norm_operatorTrace_le_traceNorm hclass).trans
  apply (traceNorm_hilbertSchmidt_mul_le hE.1 hE'.1).trans
  have hCn : 0 ≤ convexSmoothDefectConstant ε a ha δ T R f * Real.sqrt (relativeHeatMass Ω hfinite) :=
    (hilbertSchmidtNorm_nonneg _).trans hE.2
  have h := mul_le_mul hE.2 hE'.2 (hilbertSchmidtNorm_nonneg _) hCn
  exact h.trans_eq (by
    change (convexSmoothDefectConstant ε a ha δ T R f * Real.sqrt (relativeHeatMass Ω hfinite)) *
      (convexVariationDefectConstant ε a ha δ T R * Real.sqrt (relativeHeatMass Ω hfinite)) = _
    calc
      _ = (convexVariationDefectConstant ε a ha δ T R *
        convexSmoothDefectConstant ε a ha δ T R f) * Real.sqrt (relativeHeatMass Ω hfinite) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hB])

theorem uniform_convexSmoothVariation_product_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ C : ℝ, ∃ d₀ : ℕ, 0 ≤ C ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ R : ℝ, ∀ hR : 1 ≤ R, ∀ s : ℝ, ∀ hs : 0 ≤ s, ∀ hs1 : s ≤ 1,
              ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                let hR0 : 0 ≤ R := (by linarith)
                let P := positionProjection Ω
                let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s
                let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr s
                let A' := convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s
                let b' := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume
                let E := cfc (fun z : ℂ => f z.re) A - cfc (fun z : ℂ => f z.re) b * P
                let E' := A' - b' * P
                IsTraceClass (E * E') ∧ ‖operatorTrace (E * E')‖ ≤
                  C * Real.exp (-(fullWeightExponent ε / 32) * R) * relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, hdecay⟩ := cutoffExponential_convexSmoothVariation ε a ha δ T f
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨C, max D 4, hC, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR s hs hs1 r hr τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  have h := convexSmoothVariation_product_trace_control hf hcomp hf₀ Ω hfinite hpos hd4 ε
    ha hδ hδt htT hl hl2 hR hs hs1 hp r hr τ hτ
  refine ⟨h.1, h.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (hdecay R (by linarith))) (relativeHeatMass_nonneg Ω hfinite hpos hd4)

end HighDimensionalNeumannPolya
