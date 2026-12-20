module

public import HighDimensionalNeumannPolya.RawConvexVariationComparison
public import HighDimensionalNeumannPolya.ConvexDerivativeLeakTrace

/-!
Two actual terms of the raw relative trace derivative: the product of
the smooth and variation defects, and the off-position derivative term.
The actual free derivative has an exponentially small commutator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def rawDerivativeQuadraticPowers : RawIncrementPowers :=
  ⟨convexDerivativeQuadraticPowers, by norm_num [convexDerivativeQuadraticPowers]⟩

def rawDerivativeQuarticPowers : RawIncrementPowers :=
  ⟨convexDerivativeQuarticPowers, by norm_num [convexDerivativeQuarticPowers]⟩

def rawDerivativeCommutatorConstant (a : ℝ) (ha : 0 < a) : ℝ :=
  4 * rawIncrementCommutatorConstant a ha rawDerivativeQuadraticPowers +
    3 * rawIncrementCommutatorConstant a ha rawDerivativeQuarticPowers

variable {d : ℕ}

theorem rawConvexDerivative_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    let P := positionProjection Ω
    let b' := (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
    IsHilbertSchmidt (b' * P - P * b') ∧ hilbertSchmidtNorm (b' * P - P * b') ≤
      fixedProductMarkGain 0 .highX (2 * (R - 1)) * rawDerivativeCommutatorConstant a ha *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
  let P := positionProjection Ω
  let M (z : RawIncrementPowers) := (rawConvexSupportedSymbol (d := d) ha R s z.val).operator volume
  have hc := rawIncrement_commutator_control Ω hfinite hpos hd ha hR hs hs1
  have h₁ := hc rawDerivativeQuadraticPowers
  have h₂ := hc rawDerivativeQuarticPowers
  have he : (rawConvexDerivativeSymbol ha R s).operator volume * P -
      P * (rawConvexDerivativeSymbol ha R s).operator volume =
      (4 : ℂ) • (M rawDerivativeQuadraticPowers * P - P * M rawDerivativeQuadraticPowers) -
        (3 : ℂ) • (M rawDerivativeQuarticPowers * P - P * M rawDerivativeQuarticPowers) := by
    simp only [rawConvexDerivativeSymbol, boundedSymbolSub_operator,
      boundedSymbolRealScale_operator, rawDerivativeQuadraticPowers, rawDerivativeQuarticPowers,
      M, Complex.ofReal_ofNat, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  dsimp only
  rw [he]
  refine ⟨(h₁.1.smul 4).sub (h₂.1.smul 3), ?_⟩
  apply (hilbertSchmidtNorm_sub_le (h₁.1.smul 4) (h₂.1.smul 3)).trans
  rw [hilbertSchmidtNorm_smul, hilbertSchmidtNorm_smul]
  have hn4 : ‖(4 : ℂ)‖ = (4 : ℝ) := by norm_num
  have hn3 : ‖(3 : ℂ)‖ = (3 : ℝ) := by norm_num
  rw [hn4, hn3]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁.2 (by norm_num : (0 : ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left h₂.2 (by norm_num : (0 : ℝ) ≤ 3))).trans_eq
      (by dsimp only [rawDerivativeCommutatorConstant]; ring)

theorem rawConvexSmoothVariation_product_trace_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := rawConvexDampedNumerator Ω ha R τ hτ s
    let b := rawConvexReference (d := d) ha R s
    let A' := rawConvexNumeratorVariation Ω ha R τ hτ s
    let b' := (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
    let E := cfc (fun z : ℂ => f z.re) A - cfc (fun z : ℂ => f z.re) b * P
    let E' := A' - b' * P
    IsTraceClass (E * E') ∧ ‖operatorTrace (E * E')‖ ≤
      (rawVariationDefectConstant a ha R * rawConvexSmoothDefectConstant a ha R f) *
        relativeHeatMass Ω hfinite := by
  have hE := rawConvexDampedNumerator_smooth_control hf hcomp hf₀ Ω hfinite hpos hd
    ha hR hs hs1 τ hτ
  have hE' := rawConvexNumeratorVariation_defect_control Ω hfinite hpos hd ha hR hs hs1 τ hτ
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  dsimp only
  have hclass := hilbertSchmidt_mul_isTraceClass hE.1 hE'.1
  refine ⟨hclass, ?_⟩
  apply (norm_operatorTrace_le_traceNorm hclass).trans
  apply (traceNorm_hilbertSchmidt_mul_le hE.1 hE'.1).trans
  have hCn : 0 ≤ rawConvexSmoothDefectConstant a ha R f * Real.sqrt (relativeHeatMass Ω hfinite) :=
    (hilbertSchmidtNorm_nonneg _).trans hE.2
  exact (mul_le_mul hE.2 hE'.2 (hilbertSchmidtNorm_nonneg _) hCn).trans_eq (by
    calc
      _ = (rawVariationDefectConstant a ha R * rawConvexSmoothDefectConstant a ha R f) *
        Real.sqrt (relativeHeatMass Ω hfinite) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hB])

theorem rawConvexDerivativeLeak_trace_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := rawConvexDampedNumerator Ω ha R τ hτ s
    let b' := (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
    IsTraceClass (cfc (fun z : ℂ => f z.re) A * (1 - P) * b' * P) ∧
      ‖operatorTrace (cfc (fun z : ℂ => f z.re) A * (1 - P) * b' * P)‖ ≤
        fixedProductMarkGain 0 .highX (2 * (R - 1)) *
          (rawConvexSmoothDefectConstant a ha R f * rawDerivativeCommutatorConstant a ha) *
            relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let A := rawConvexDampedNumerator Ω ha R τ hτ s
  let b := rawConvexReference (d := d) ha R s
  let b' := (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
  let F := cfc (fun z : ℂ => f z.re) A
  let G := cfc (fun z : ℂ => f z.re) b
  have hPP : P * P = P := positionProjection_idempotent Ω
  have hE := rawConvexDampedNumerator_smooth_control hf hcomp hf₀ Ω hfinite hpos hd
    ha hR hs hs1 τ hτ
  have hc := rawConvexDerivative_commutator_control Ω hfinite hpos hd ha hR hs hs1
  have heF : F * (1 - P) = (F - G * P) * (1 - P) := by
    simp only [sub_mul, mul_sub, mul_one, mul_assoc, hPP]
    abel
  have hF : IsHilbertSchmidt (F * (1 - P)) := heF ▸ hE.1.comp_right (1 - P)
  have hnF : hilbertSchmidtNorm (F * (1 - P)) ≤
      rawConvexSmoothDefectConstant a ha R f * Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [heF]
    exact (hilbertSchmidtNorm_mul_contraction_right hE.1 (norm_positionComplement_le Ω)).trans hE.2
  have heM : (1 - P) * b' * P = (b' * P - P * b') * P := by
    simp only [sub_mul, one_mul, mul_assoc, hPP]
  have hM : IsHilbertSchmidt ((1 - P) * b' * P) := heM ▸ hc.1.comp_right P
  have hnM : hilbertSchmidtNorm ((1 - P) * b' * P) ≤
      fixedProductMarkGain 0 .highX (2 * (R - 1)) * rawDerivativeCommutatorConstant a ha *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [heM]
    exact (hilbertSchmidtNorm_mul_contraction_right hc.1 (norm_positionProjection_le Ω)).trans hc.2
  have he : F * (1 - P) * b' * P = (F * (1 - P)) * ((1 - P) * b' * P) := by
    have hQ : (1 - P) * (1 - P) = 1 - P := by
      simp only [mul_sub, sub_mul, one_mul, mul_one, hPP, sub_self, sub_zero]
    rw [← mul_assoc, ← mul_assoc, mul_assoc F (1 - P) (1 - P), hQ]
  have hclass := hilbertSchmidt_mul_isTraceClass hF hM
  dsimp only
  rw [he]
  refine ⟨hclass, ?_⟩
  apply (norm_operatorTrace_le_traceNorm hclass).trans
  apply (traceNorm_hilbertSchmidt_mul_le hF hM).trans
  have hCn : 0 ≤ rawConvexSmoothDefectConstant a ha R f * Real.sqrt (relativeHeatMass Ω hfinite) :=
    (hilbertSchmidtNorm_nonneg _).trans hnF
  exact (mul_le_mul hnF hnM (hilbertSchmidtNorm_nonneg _) hCn).trans_eq (by
    calc
      _ = fixedProductMarkGain 0 .highX (2 * (R - 1)) *
        (rawConvexSmoothDefectConstant a ha R f * rawDerivativeCommutatorConstant a ha) *
          Real.sqrt (relativeHeatMass Ω hfinite) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (relativeHeatMass_nonneg Ω hfinite hpos hd)])

theorem cutoffExponential_rawSmoothVariation (a : ℝ) (ha : 0 < a) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent 0 / 32)
      (fun R => rawVariationDefectConstant a ha R * rawConvexSmoothDefectConstant a ha R f) := by
  have h := (cutoffExponential_rawVariation a ha).mul_polynomial
    (cutoffPolynomial_rawConvexSmoothDefect a ha f)
    (show 0 < fullWeightExponent 0 / 16 from div_pos (fullWeightExponent_pos 0) (by norm_num))
  simpa only [show fullWeightExponent 0 / 16 / 2 = fullWeightExponent 0 / 32 by ring] using h

theorem cutoffExponential_rawDerivativeLeak (a : ℝ) (ha : 0 < a) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent 0 / 8)
      (fun R => fixedProductMarkGain 0 .highX (2 * (R - 1)) *
        (rawConvexSmoothDefectConstant a ha R f * rawDerivativeCommutatorConstant a ha)) := by
  have h := (cutoffExponential_highXGain 0).mul_polynomial
    ((cutoffPolynomial_rawConvexSmoothDefect a ha f).mul
      (CutoffPolynomialBound.const (rawDerivativeCommutatorConstant a ha)))
    (show 0 < fullWeightExponent 0 / 4 from div_pos (fullWeightExponent_pos 0) (by norm_num))
  simpa only [show fullWeightExponent 0 / 4 / 2 = fullWeightExponent 0 / 8 by ring] using h

end HighDimensionalNeumannPolya
