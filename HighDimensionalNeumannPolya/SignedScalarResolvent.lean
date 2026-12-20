module

public import HighDimensionalNeumannPolya.SignedSourceFactors

/-!
The manuscript's scalar H and H-1 with genuine continued denominators.
The positive imaginary part is needed only where b is nonzero. Every
other momentum has H = 1. No upper bound on the active coordinate is used.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem signedScalarRelative_denominator_eq {b : Point d → ℝ} {q : Point d → ℂ}
    (ε : ℝ≥0) (a t Λ : ℝ) (y : Point d) :
    (Λ : ℂ)⁻¹ * physicalSignedNu b (fun z => (Complex.sqrt (q z))⁻¹) ε a t y =
      ((b y ^ 2 * physicalSignedScalarNumerator ε a t y / Λ : ℝ) : ℂ) / q y := by
  rw [physicalSignedNu_inverseRoot_eq]
  simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

theorem signedScalarRelative_denominator_ne_zero {b : Point d → ℝ} {q : Point d → ℂ}
    (ε : ℝ≥0) (a t Λ : ℝ) {c : ℝ} (hc : 0 < c)
    (him : ∀ y, b y ≠ 0 → c ≤ (q y).im) (y : Point d) :
    1 - (Λ : ℂ)⁻¹ *
      physicalSignedNu b (fun z => (Complex.sqrt (q z))⁻¹) ε a t y ≠ 0 := by
  by_cases hb : b y = 0
  · simp only [physicalSignedNu, hb, Complex.ofReal_zero, zero_mul,
      zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    exact one_ne_zero
  · rw [signedScalarRelative_denominator_eq]
    exact complex_scalar_relative_denominator_ne_zero hc (him y hb)

theorem signedScalarRelative_norm_le {b : Point d → ℝ} {q : Point d → ℂ}
    (ε : ℝ≥0) (a t Λ : ℝ) {c : ℝ} (hc : 0 < c)
    (him : ∀ y, b y ≠ 0 → c ≤ (q y).im) (y : Point d) (hb : b y ≠ 0) :
    ‖scalarRelativeMultiplier Λ
      (physicalSignedNu b (fun z => (Complex.sqrt (q z))⁻¹) ε a t) y‖ ≤ ‖q y‖ / c := by
  unfold scalarRelativeMultiplier
  rw [signedScalarRelative_denominator_eq]
  exact complex_scalar_relative_norm_le hc (him y hb)

theorem signedScalarRelative_source_value {ε : ℝ≥0} {a t Λ c C : ℝ}
    {N : ℕ} {b : Point d → ℝ} {q : Point d → ℂ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (him : ∀ y, b y ≠ 0 → c ≤ (q y).im)
    (hq : ComplexSourcePolynomialControl ε t N C q)
    (e : Point d) (he : ‖e‖ = 1) (ξ : Point d)
    (hx : -1 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ) :
    ‖scalarRelativeMultiplier Λ
      (physicalSignedNu b (fun z => (Complex.sqrt (q z))⁻¹) ε a t)
        (physicalMomentum ξ)‖ ≤
      (1 + C / c) * sourcePolynomialBase ε t e ξ ^ N := by
  let B := sourcePolynomialBase ε t e ξ
  have hB : 1 ≤ B ^ N := one_le_pow₀ (sourcePolynomialBase_one_le ε t e ξ)
  have hB0 : 0 ≤ B ^ N := pow_nonneg (sourcePolynomialBase_nonneg ε t e ξ) N
  by_cases hb : b (physicalMomentum ξ) = 0
  · have hν : physicalSignedNu b (fun z => (Complex.sqrt (q z))⁻¹) ε a t
        (physicalMomentum ξ) = 0 := by
      simp only [physicalSignedNu, hb, Complex.ofReal_zero, zero_mul,
        zero_pow (by decide : 2 ≠ 0)]
    rw [scalarRelativeMultiplier_one hν, norm_one]
    change 1 ≤ (1 + C / c) * B ^ N
    nlinarith only [hB, mul_nonneg (div_nonneg hC hc.le) hB0]
  · calc
      _ ≤ ‖q (physicalMomentum ξ)‖ / c :=
        signedScalarRelative_norm_le ε a t Λ hc him _ hb
      _ ≤ (C * B ^ N) / c :=
        div_le_div_of_nonneg_right (hq e he ξ hx).1 hc.le
      _ ≤ (1 + C / c) * sourcePolynomialBase ε t e ξ ^ N := by
        change _ ≤ (1 + C / c) * B ^ N
        rw [mul_div_right_comm]
        nlinarith only [hB0]

def signedInverseRootControlConstant (η C : ℝ) : ℝ :=
  η⁻¹ + (η⁻¹) ^ 3 * C

theorem signedInverseRootControlConstant_nonneg {η C : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) :
    0 ≤ signedInverseRootControlConstant η C := by
  unfold signedInverseRootControlConstant
  positivity

def signedScalarRelativeControlConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (M η C c Λ₀ : ℝ) : ℝ :=
  let A := 1 + C / c
  A + A ^ 2 * Λ₀⁻¹ *
    sourceSignedNuConstant ε a ha M (signedInverseRootControlConstant η C)

theorem signedScalarRelativeControlConstant_nonneg {ε : ℝ≥0} {a M η C c Λ₀ : ℝ}
    (ha : 0 < a) (_hM : 0 ≤ M) (_hη : 0 < η) (hC : 0 ≤ C)
    (hc : 0 < c) (hΛ₀ : 0 < Λ₀) :
    0 ≤ signedScalarRelativeControlConstant ε a ha M η C c Λ₀ := by
  unfold signedScalarRelativeControlConstant sourceSignedNuConstant
  have hn := sourceSignedNumeratorConstant_nonneg ε ha
  positivity

theorem complexSourcePolynomialControl_signedScalarRelative
    {ε : ℝ≥0} {a t Λ Λ₀ M η C c : ℝ} {N : ℕ}
    {b : Point d → ℝ} {q : Point d → ℂ}
    (ha : 0 < a) (hM : 0 ≤ M) (hη : 0 < η) (hC : 0 ≤ C) (hc : 0 < c)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ)
    (hb : ContDiff ℝ 1 b) (hq : Differentiable ℝ q)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hreal : ∀ y, η ^ 2 ≤ (q y).re)
    (him : ∀ y, b y ≠ 0 → c ≤ (q y).im)
    (hqc : ComplexSourcePolynomialControl ε t N C q) :
    ComplexSourcePolynomialControl ε t (4 * N + 4)
      (signedScalarRelativeControlConstant ε a ha M η C c Λ₀)
      (scalarRelativeMultiplier Λ
        (physicalSignedNu b (fun z => (Complex.sqrt (q z))⁻¹) ε a t)) := by
  have hpos : ∀ y, 0 < (q y).re := fun y => (sq_pos_of_pos hη).trans_le (hreal y)
  have hJ := differentiable_inversePrincipalRoot_physical hq hpos
  have hJc := hqc.inversePrincipalRoot hq hC hη hreal
  have hν := complexSourcePolynomialControl_signedNu ε ha t hM
    (signedInverseRootControlConstant_nonneg hη hC)
    (hb.differentiable (by norm_num)) hJ hv hd hJc
  have hνdiff := (Complex.ofRealCLM.differentiable.comp
    (hb.differentiable (by norm_num))).mul hJ |>.pow 2 |>.mul
      (Complex.ofRealCLM.differentiable.comp
        ((contDiff_physicalSignedScalarNumerator ε ha t).differentiable (by norm_num)))
  have hA : 0 ≤ 1 + C / c := by positivity
  have hνC : 0 ≤ sourceSignedNuConstant ε a ha M (signedInverseRootControlConstant η C) := by
    unfold sourceSignedNuConstant
    exact mul_nonneg (by positivity) (sourceSignedNumeratorConstant_nonneg ε ha)
  have h := complexSourcePolynomialControl_scalarRelative
    (ν := physicalSignedNu b (fun z => (Complex.sqrt (q z))⁻¹) ε a t)
    hνdiff (signedScalarRelative_denominator_ne_zero ε a t Λ hc him) hν hνC hA
    hΛ₀ hΛ (signedScalarRelative_source_value hc hC him hqc)
  convert h using 1 <;> first | rfl | omega

theorem complexSourcePolynomialControl_signedScalarRelativePart
    {ε : ℝ≥0} {a t Λ Λ₀ M η C c : ℝ} {N : ℕ}
    {b : Point d → ℝ} {q : Point d → ℂ}
    (ha : 0 < a) (hM : 0 ≤ M) (hη : 0 < η) (hC : 0 ≤ C) (hc : 0 < c)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ)
    (hb : ContDiff ℝ 1 b) (hq : Differentiable ℝ q)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hreal : ∀ y, η ^ 2 ≤ (q y).re)
    (him : ∀ y, b y ≠ 0 → c ≤ (q y).im)
    (hqc : ComplexSourcePolynomialControl ε t N C q) :
    ComplexSourcePolynomialControl ε t (4 * N + 4)
      (signedScalarRelativeControlConstant ε a ha M η C c Λ₀ + 1)
      (fun y => scalarRelativeMultiplier Λ
        (physicalSignedNu b (fun z => (Complex.sqrt (q z))⁻¹) ε a t) y - 1) := by
  have hpos : ∀ y, 0 < (q y).re := fun y => (sq_pos_of_pos hη).trans_le (hreal y)
  have hJ := differentiable_inversePrincipalRoot_physical hq hpos
  have hνdiff := (Complex.ofRealCLM.differentiable.comp
    (hb.differentiable (by norm_num))).mul hJ |>.pow 2 |>.mul
      (Complex.ofRealCLM.differentiable.comp
        ((contDiff_physicalSignedScalarNumerator ε ha t).differentiable (by norm_num)))
  have hH := complexSourcePolynomialControl_signedScalarRelative ha hM hη hC hc hΛ₀ hΛ
    hb hq hv hd hreal him hqc
  have hHdiff := differentiable_scalarRelativeMultiplier hνdiff
    (signedScalarRelative_denominator_ne_zero ε a t Λ hc him)
  have h1 := (complexSourcePolynomialControl_one (d := d) ε t).mono_degree
    (by norm_num : (0 : ℝ) ≤ 1) (by omega : 0 ≤ 4 * N + 4)
  exact hH.sub h1 hHdiff (differentiable_const (1 : ℂ))

end HighDimensionalNeumannPolya
