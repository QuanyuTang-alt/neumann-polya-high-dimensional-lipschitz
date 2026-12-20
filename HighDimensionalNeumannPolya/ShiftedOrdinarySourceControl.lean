module

public import HighDimensionalNeumannPolya.OrdinaryShiftedAnalyticFamily
public import HighDimensionalNeumannPolya.SourceScalarFactors

/-!
Genuine physical source control for the ordinary inverse root at every
shifted upper-strip parameter. The original frozen translation remains
unchanged. Real shifts are handled with their actual directional
derivatives, and no bound on the active momentum is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalOrdinaryShiftedLinear (ε : ℝ≥0) (t s u σ : ℝ)
    (r : Point d) (j : Fin d) (y : Point d) : ℂ :=
  physicalOrdinaryLinear ε t u σ r j y +
    2 * (physicalOrdinaryShiftTerm s σ r j y : ℂ) +
      ((s ^ 2 : ℝ) : ℂ) + (2 * Complex.I) * ((s * u : ℝ) : ℂ)

def physicalOrdinaryShiftedDenominator (ε : ℝ≥0) (t l s u σ : ℝ)
    (r : Point d) (j : Fin d) (y : Point d) : ℂ :=
  physicalOrdinaryShiftedLinear ε t s u σ r j y *
    physicalOrdinaryShiftedLinear ε t s u σ r j y +
      (l : ℂ) * (physicalCentralCutoff ((d : ℝ) / 2) y : ℂ)

def physicalOrdinaryShiftedInverseRoot (ε : ℝ≥0) (t l s u σ : ℝ)
    (r : Point d) (j : Fin d) (y : Point d) : ℂ :=
  (Complex.sqrt (physicalOrdinaryShiftedDenominator ε t l s u σ r j y))⁻¹

def sourceOrdinaryShiftedLinearConstant (ε : ℝ≥0) (T : ℝ) : ℝ :=
  sourceOrdinaryLinearConstant ε T + 2 * (1 + ε) + 3

def sourceOrdinaryShiftedDenominatorConstant (ε : ℝ≥0) (T : ℝ) : ℝ :=
  2 * sourceOrdinaryShiftedLinearConstant ε T ^ 2 +
    4 * (1 + centralCutoffLipschitzBound)

theorem sourceOrdinaryShiftedLinearConstant_nonneg (ε : ℝ≥0)
    {T : ℝ} (hT : 0 ≤ T) : 0 ≤ sourceOrdinaryShiftedLinearConstant ε T := by
  unfold sourceOrdinaryShiftedLinearConstant
  have h := sourceOrdinaryLinearConstant_nonneg ε hT
  positivity

theorem sourceOrdinaryShiftedDenominatorConstant_nonneg (ε : ℝ≥0) (T : ℝ) :
    0 ≤ sourceOrdinaryShiftedDenominatorConstant ε T := by
  unfold sourceOrdinaryShiftedDenominatorConstant
  positivity

theorem contDiff_physicalOrdinaryShiftedLinear (ε : ℝ≥0) (t s u σ : ℝ)
    (r : Point d) (j : Fin d) :
    ContDiff ℝ 1 (physicalOrdinaryShiftedLinear ε t s u σ r j) := by
  unfold physicalOrdinaryShiftedLinear
  exact (((contDiff_physicalOrdinaryLinear ε t u σ r j).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_physicalOrdinaryShiftTerm s σ r j)))).add contDiff_const).add contDiff_const

theorem contDiff_physicalOrdinaryShiftedDenominator (ε : ℝ≥0) (t l s u σ : ℝ)
    (r : Point d) (j : Fin d) :
    ContDiff ℝ 1 (physicalOrdinaryShiftedDenominator ε t l s u σ r j) :=
  ((contDiff_physicalOrdinaryShiftedLinear ε t s u σ r j).mul
    (contDiff_physicalOrdinaryShiftedLinear ε t s u σ r j)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_physicalCentralCutoff _).of_le (by norm_num))))

theorem physicalOrdinaryShiftedDenominator_literal (ε : ℝ≥0) (t l s u σ : ℝ)
    (r ξ : Point d) (j : Fin d) :
    physicalOrdinaryShiftedDenominator ε t l s u σ r j (physicalMomentum ξ) =
      ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ ((s : ℂ) + Complex.I * u) := by
  unfold physicalOrdinaryShiftedDenominator physicalOrdinaryShiftedLinear
    physicalOrdinaryLinear physicalOrdinaryShiftTerm
  rw [physicalFrozenD_physicalMomentum]
  unfold ordinaryFrozenDenominatorPolynomial ordinaryDenominatorPolynomial
  push_cast
  ring_nf
  norm_num [Complex.I_sq]; ring

theorem complexSourcePolynomialControl_signedOrdinaryShift (ε : ℝ≥0) (t : ℝ)
    {s σ : ℝ} (hε : (ε : ℝ) ≤ 1)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val) :
    ComplexSourcePolynomialControl ε t 1 (1 + ε)
      (fun y => (physicalOrdinaryShiftTerm s σ r j y : ℂ)) := by
  have h := (sourcePolynomialControl_ordinaryShift ε t hε (abs_nonneg s)
    r hr j hσ hs).ofReal
      ((contDiff_physicalOrdinaryShiftTerm |s| σ r j (n := 1)).differentiable (by norm_num))
  by_cases hs₀ : 0 ≤ s
  · simpa only [abs_of_nonneg hs₀] using h
  · have he : (fun y => (physicalOrdinaryShiftTerm s σ r j y : ℂ)) =
        fun y => -(physicalOrdinaryShiftTerm |s| σ r j y : ℂ) := by
      funext y
      simp only [physicalOrdinaryShiftTerm, abs_of_neg (lt_of_not_ge hs₀)]
      push_cast
      ring
    rw [he]
    exact h.neg

theorem complexSourcePolynomialControl_ordinaryShiftedLinear (ε : ℝ≥0)
    {t T s u σ : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hε : (ε : ℝ) ≤ 1)
    (hu : 0 ≤ u) (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (huε : u ≤ ε * decayWeight j.val) :
    ComplexSourcePolynomialControl ε t 1 (sourceOrdinaryShiftedLinearConstant ε T)
      (physicalOrdinaryShiftedLinear ε t s u σ r j) := by
  have hlinear := complexSourcePolynomialControl_ordinaryLinear ε ht htT hε hu r hr j hσ huε
  have hdlinear := (contDiff_physicalOrdinaryLinear ε t u σ r j).differentiable (by norm_num)
  have hdshift : Differentiable ℝ (fun y => (physicalOrdinaryShiftTerm s σ r j y : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp
      ((contDiff_physicalOrdinaryShiftTerm s σ r j (n := 1)).differentiable (by norm_num))
  have hshift := (complexSourcePolynomialControl_signedOrdinaryShift ε t hε r hr j hσ hs).smul
    hdshift (2 : ℂ)
  simp only [Complex.norm_two] at hshift
  have hεw : (ε : ℝ) * decayWeight j.val ≤ ε := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg
  have hs₁ : |s| ≤ 1 := hs.trans (hεw.trans hε)
  have hu₁ : u ≤ 1 := huε.trans (hεw.trans hε)
  have hssq : s ^ 2 ≤ 1 := by nlinarith only [sq_abs s, hs₁, abs_nonneg s]
  have hsu : |s * u| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hu]
    exact (mul_le_mul hs₁ hu₁ hu zero_le_one).trans_eq (mul_one _)
  let c : ℂ := ((s ^ 2 : ℝ) : ℂ) + (2 * Complex.I) * ((s * u : ℝ) : ℂ)
  have hc : ‖c‖ ≤ 3 := by
    calc
      _ ≤ ‖((s ^ 2 : ℝ) : ℂ)‖ + ‖(2 * Complex.I) * ((s * u : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = s ^ 2 + 2 * |s * u| := by
        simp only [norm_mul, Complex.norm_two, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s), ← abs_mul]
      _ ≤ _ := by linarith only [hssq, hsu]
  have hconst := (complexSourcePolynomialControl_const (d := d) ε t c
    (by norm_num) hc).mono_degree (by norm_num) (by decide : 0 ≤ 1)
  have h₂ := hlinear.add hshift hdlinear ((differentiable_const (2 : ℂ)).mul hdshift)
  have h := h₂.add hconst (hdlinear.add ((differentiable_const (2 : ℂ)).mul hdshift))
    (differentiable_const c)
  unfold sourceOrdinaryShiftedLinearConstant
  convert h using 1
  funext y
  dsimp only [physicalOrdinaryShiftedLinear, c]
  ring

theorem complexSourcePolynomialControl_ordinaryShiftedDenominator (hd : 2 ≤ d)
    (ε : ℝ≥0) {t T l s u σ : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hε : (ε : ℝ) ≤ 1) (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hu : 0 ≤ u)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (huε : u ≤ ε * decayWeight j.val) :
    ComplexSourcePolynomialControl ε t 2 (sourceOrdinaryShiftedDenominatorConstant ε T)
      (physicalOrdinaryShiftedDenominator ε t l s u σ r j) := by
  have hC := sourceOrdinaryShiftedLinearConstant_nonneg ε (ht.trans htT)
  have hlinear := complexSourcePolynomialControl_ordinaryShiftedLinear ε ht htT hε
    hu r hr j hσ hs huε
  have hdiff := (contDiff_physicalOrdinaryShiftedLinear ε t s u σ r j).differentiable
    (by norm_num)
  have hsq := hlinear.mul hdiff hdiff hC hC hlinear
  have hmc := (sourcePolynomialControl_centralCutoff hd ε t).ofReal
    ((contDiff_physicalCentralCutoff _).differentiable (by norm_num))
  have hlconst := complexSourcePolynomialControl_const (d := d) ε t (l : ℂ)
    (by norm_num : (0 : ℝ) ≤ 2) (by simpa only [Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hl] using hl₂)
  have hprod := hlconst.mul (differentiable_const (l : ℂ))
    (Complex.ofRealCLM.differentiable.comp ((contDiff_physicalCentralCutoff _).differentiable
      (by norm_num))) (by norm_num)
    (add_nonneg zero_le_one centralCutoffLipschitzBound.coe_nonneg) hmc
  have hlift := hprod.mono_degree
    (by positivity : 0 ≤ 2 * 2 * (1 + (centralCutoffLipschitzBound : ℝ))) (by decide : 0 + 0 ≤ 2)
  have h := hsq.add hlift (hdiff.mul hdiff)
    ((differentiable_const (l : ℂ)).mul (Complex.ofRealCLM.differentiable.comp
      ((contDiff_physicalCentralCutoff _).differentiable (by norm_num))))
  unfold sourceOrdinaryShiftedDenominatorConstant
  convert h using 1 <;> first | rfl | ring

theorem physicalOrdinaryShiftedDenominator_re_lower (ε : ℝ≥0)
    {δ t l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) (y : Point d) :
    (δ / 2) ^ 2 ≤ (physicalOrdinaryShiftedDenominator ε t l s u σ r j y).re := by
  have h := ordinaryFrozenDenominator_shifted_re_lower ε hδ hδt hl hε hεδ r hr j hσ
    hs hu huε (ξ := momentumToFrequency y)
  rwa [← physicalOrdinaryShiftedDenominator_literal, physicalMomentum_momentumToFrequency] at h

theorem contDiff_physicalOrdinaryShiftedInverseRoot (ε : ℝ≥0)
    {δ t l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) :
    ContDiff ℝ 1 (physicalOrdinaryShiftedInverseRoot ε t l s u σ r j) :=
  contDiff_inversePrincipalRoot_physical
    (contDiff_physicalOrdinaryShiftedDenominator ε t l s u σ r j)
    (fun y => (by positivity : (0 : ℝ) < (δ / 2) ^ 2).trans_le
      (physicalOrdinaryShiftedDenominator_re_lower ε hδ hδt hl hε hεδ r hr j hσ hs hu huε y))

theorem complexSourcePolynomialControl_ordinaryShiftedInverseRoot (hd : 2 ≤ d)
    (ε : ℝ≥0) {δ t T l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) :
    ComplexSourcePolynomialControl ε t 2
      ((δ / 2)⁻¹ + ((δ / 2)⁻¹) ^ 3 * sourceOrdinaryShiftedDenominatorConstant ε T)
        (physicalOrdinaryShiftedInverseRoot ε t l s u σ r j) :=
  (complexSourcePolynomialControl_ordinaryShiftedDenominator hd ε (hδ.le.trans hδt) htT
    (hε.trans (by norm_num)) hl hl₂ hu r hr j hσ hs huε).inversePrincipalRoot
      ((contDiff_physicalOrdinaryShiftedDenominator ε t l s u σ r j).differentiable
        (by norm_num)) (sourceOrdinaryShiftedDenominatorConstant_nonneg ε T) (by linarith)
      (physicalOrdinaryShiftedDenominator_re_lower ε hδ hδt hl hε hεδ r hr j hσ hs hu huε)

end HighDimensionalNeumannPolya
