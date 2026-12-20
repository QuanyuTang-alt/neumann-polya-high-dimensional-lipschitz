module

public import HighDimensionalNeumannPolya.PhysicalContinuedDenominators
public import HighDimensionalNeumannPolya.OriginalAnalyticMultipliers

/-!
Uniform polynomial value and real momentum derivative control for the
literal ordinary and central inverse-root multipliers. No estimate on
the maximum of the active ordinary momentum is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem sourcePolynomialControl_centralCutoff (hd : 2 ≤ d) (ε : ℝ≥0) (t : ℝ) :
    SourcePolynomialControl (d := d) ε t 0 (1 + centralCutoffLipschitzBound)
      (physicalCentralCutoff (d := d) ((d : ℝ) / 2)) := by
  intro e he ξ _
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 1 ≤ (d : ℝ) / 2 := by linarith only [hdR]
  have hv := FrozenTrial.centralCutoff_le_one (‖physicalMomentum ξ‖ ^ 2 / ((d : ℝ) / 2))
  have hn := FrozenTrial.centralCutoff_nonneg (‖physicalMomentum ξ‖ ^ 2 / ((d : ℝ) / 2))
  have hd' := ContinuousLinearMap.le_opNorm
    (fderiv ℝ (physicalCentralCutoff ((d : ℝ) / 2)) (physicalMomentum ξ)) e
  rw [he, mul_one, Real.norm_eq_abs] at hd'
  simp only [pow_zero, mul_one]
  constructor
  · change |FrozenTrial.centralCutoff _| ≤ _
    rw [abs_of_nonneg hn]
    exact hv.trans (le_add_of_nonneg_right centralCutoffLipschitzBound.coe_nonneg)
  · exact (hd'.trans (physicalCentralCutoff_fderiv_le hp _)).trans
      (by
        have hb : (centralCutoffLipschitzBound : ℝ) =
            8 * FrozenTrial.transitionDerivativeBound := rfl
        rw [← hb]
        linarith)

def sourceOrdinaryLinearConstant (ε : ℝ≥0) (T : ℝ) : ℝ :=
  sourceDConstant ε T + 1 + 4 * (1 + ε)

theorem sourceOrdinaryLinearConstant_nonneg (ε : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ sourceOrdinaryLinearConstant ε T := by
  unfold sourceOrdinaryLinearConstant sourceDConstant
  positivity

theorem complexSourcePolynomialControl_ordinaryLinear (ε : ℝ≥0) {t T u σ : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (hε : (ε : ℝ) ≤ 1) (hu : 0 ≤ u)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (huε : u ≤ ε * decayWeight j.val) :
    ComplexSourcePolynomialControl ε t 1 (sourceOrdinaryLinearConstant ε T)
      (physicalOrdinaryLinear ε t u σ r j) := by
  have hD := (sourcePolynomialControl_D ε ht htT hε r hr).ofReal
    ((contDiff_physicalFrozenD ε t r (n := 1)).differentiable (by norm_num))
  have hshift := (sourcePolynomialControl_ordinaryShift ε t hε hu r hr j hσ huε).ofReal
    ((contDiff_physicalOrdinaryShiftTerm u σ r j (n := 1)).differentiable (by norm_num))
  have huε' : u ≤ ε := huε.trans
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg)
  have hu1 : u ≤ 1 := huε'.trans hε
  have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu, hu1]
  have huconst := (complexSourcePolynomialControl_const (d := d) ε t
    ((-u ^ 2 : ℝ) : ℂ) (by norm_num : (0 : ℝ) ≤ 1)
      (by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (sq_nonneg u)] using hu2)).mono_degree (by norm_num) (by decide : 0 ≤ 1)
  have hI := complexSourcePolynomialControl_const (d := d) ε t (2 * Complex.I)
    (by norm_num : (0 : ℝ) ≤ 2) (by simp only [norm_mul, Complex.norm_two, Complex.norm_I]; norm_num)
  have hprod := hI.mul (differentiable_const (2 * Complex.I))
    ((Complex.ofRealCLM.differentiable).comp
      ((contDiff_physicalOrdinaryShiftTerm u σ r j (n := 1)).differentiable (by norm_num)))
    (by norm_num) (by positivity : 0 ≤ 1 + (ε : ℝ)) hshift
  have hDdiff : Differentiable ℝ (fun y => (physicalFrozenD ε t r y : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp
      ((contDiff_physicalFrozenD ε t r (n := 1)).differentiable (by norm_num))
  have hadd := hD.add huconst hDdiff (differentiable_const ((-u ^ 2 : ℝ) : ℂ))
  have h := hadd.add hprod (hDdiff.add (differentiable_const ((-u ^ 2 : ℝ) : ℂ)))
    ((differentiable_const (2 * Complex.I)).mul
      (Complex.ofRealCLM.differentiable.comp
        ((contDiff_physicalOrdinaryShiftTerm u σ r j (n := 1)).differentiable (by norm_num))))
  unfold sourceOrdinaryLinearConstant
  convert h using 1 <;> first | rfl | ring

def sourceOrdinaryDenominatorConstant (ε : ℝ≥0) (T : ℝ) : ℝ :=
  2 * sourceOrdinaryLinearConstant ε T ^ 2 + 4 * (1 + centralCutoffLipschitzBound)

def sourceCentralDenominatorConstant (ε : ℝ≥0) (T : ℝ) : ℝ :=
  2 * sourceDConstant ε T ^ 2 + 6 * (1 + centralCutoffLipschitzBound)

theorem complexSourcePolynomialControl_ordinaryDenominator (hd : 2 ≤ d)
    (ε : ℝ≥0) {t T l u σ : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hε : (ε : ℝ) ≤ 1) (hl : 0 ≤ l) (hl2 : l ≤ 2) (hu : 0 ≤ u)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (huε : u ≤ ε * decayWeight j.val) :
    ComplexSourcePolynomialControl ε t 2 (sourceOrdinaryDenominatorConstant ε T)
      (physicalOrdinaryDenominator ε t l u σ r j) := by
  have hT : 0 ≤ T := ht.trans htT
  have hlinear := complexSourcePolynomialControl_ordinaryLinear ε ht htT hε hu r hr j hσ huε
  have hdiff := (contDiff_physicalOrdinaryLinear ε t u σ r j).differentiable (by norm_num)
  have hsq := hlinear.mul hdiff hdiff (sourceOrdinaryLinearConstant_nonneg ε hT)
    (sourceOrdinaryLinearConstant_nonneg ε hT) hlinear
  have hmc := (sourcePolynomialControl_centralCutoff hd ε t).ofReal
    ((contDiff_physicalCentralCutoff _).differentiable (by norm_num))
  have hlconst := complexSourcePolynomialControl_const (d := d) ε t (l : ℂ)
    (by norm_num : (0 : ℝ) ≤ 2) (by simpa only [Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hl] using hl2)
  have hprod := hlconst.mul (differentiable_const (l : ℂ))
    (Complex.ofRealCLM.differentiable.comp ((contDiff_physicalCentralCutoff _).differentiable
      (by norm_num))) (by norm_num)
    (add_nonneg zero_le_one centralCutoffLipschitzBound.coe_nonneg) hmc
  have hlift := hprod.mono_degree
    (by positivity : 0 ≤ 2 * 2 * (1 + (centralCutoffLipschitzBound : ℝ))) (by decide : 0 + 0 ≤ 2)
  have h := hsq.add hlift (hdiff.mul hdiff)
    ((differentiable_const (l : ℂ)).mul (Complex.ofRealCLM.differentiable.comp
      ((contDiff_physicalCentralCutoff _).differentiable (by norm_num))))
  unfold sourceOrdinaryDenominatorConstant
  convert h using 1 <;> first | rfl | ring

theorem complexSourcePolynomialControl_centralDenominator (hd : 2 ≤ d)
    (ε : ℝ≥0) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hε : (ε : ℝ) ≤ 1)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : ℂ) (hz : ‖z‖ ≤ 3) :
    ComplexSourcePolynomialControl ε t 2 (sourceCentralDenominatorConstant ε T)
      (physicalCentralDenominator ε t r z) := by
  have hT : 0 ≤ T := ht.trans htT
  have hD := (sourcePolynomialControl_D ε ht htT hε r hr).ofReal
    ((contDiff_physicalFrozenD ε t r (n := 1)).differentiable (by norm_num))
  have hdiff := Complex.ofRealCLM.differentiable.comp
    ((contDiff_physicalFrozenD ε t r (n := 1)).differentiable (by norm_num))
  have hC : 0 ≤ sourceDConstant ε T := by unfold sourceDConstant; positivity
  have hsq := hD.mul hdiff hdiff hC hC hD
  have hmc := (sourcePolynomialControl_centralCutoff hd ε t).ofReal
    ((contDiff_physicalCentralCutoff _).differentiable (by norm_num))
  have hzconst := complexSourcePolynomialControl_const (d := d) ε t z
    (by norm_num : (0 : ℝ) ≤ 3) hz
  have hprod := hzconst.mul (differentiable_const z)
    (Complex.ofRealCLM.differentiable.comp ((contDiff_physicalCentralCutoff _).differentiable
      (by norm_num))) (by norm_num)
    (add_nonneg zero_le_one centralCutoffLipschitzBound.coe_nonneg) hmc
  have hlift := hprod.mono_degree
    (by positivity : 0 ≤ 2 * 3 * (1 + (centralCutoffLipschitzBound : ℝ))) (by decide : 0 + 0 ≤ 2)
  have h := hsq.add hlift (hdiff.mul hdiff)
    ((differentiable_const z).mul (Complex.ofRealCLM.differentiable.comp
      ((contDiff_physicalCentralCutoff _).differentiable (by norm_num))))
  unfold sourceCentralDenominatorConstant
  convert h using 1 <;> first | rfl | ring

theorem ComplexSourcePolynomialControl.inversePrincipalRoot {ε : ℝ≥0} {t C η : ℝ}
    {N : ℕ} {q : Point d → ℂ} (hc : ComplexSourcePolynomialControl ε t N C q)
    (hq : Differentiable ℝ q) (hC : 0 ≤ C) (hη : 0 < η)
    (hreal : ∀ y, η ^ 2 ≤ (q y).re) :
    ComplexSourcePolynomialControl ε t N (η⁻¹ + (η⁻¹) ^ 3 * C)
      (fun y => (Complex.sqrt (q y))⁻¹) := by
  intro e he ξ hx
  have hB : 1 ≤ sourcePolynomialBase ε t e ξ ^ N :=
    one_le_pow₀ (sourcePolynomialBase_one_le ε t e ξ)
  have hB0 := pow_nonneg (sourcePolynomialBase_nonneg ε t e ξ) N
  have hinv : 0 ≤ η⁻¹ := (inv_pos.mpr hη).le
  have hcoef : 0 ≤ (η⁻¹) ^ 3 * C := mul_nonneg (pow_nonneg hinv 3) hC
  constructor
  · exact (inversePrincipalRoot_norm_le hη (hreal _)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hB hinv, mul_nonneg hcoef hB0])
  · calc
      _ ≤ (η⁻¹) ^ 3 * ‖fderiv ℝ q (physicalMomentum ξ) e‖ :=
        inversePrincipalRoot_physical_derivative_le hη (hq _) (hreal _) e
      _ ≤ (η⁻¹) ^ 3 * (C * sourcePolynomialBase ε t e ξ ^ N) :=
        mul_le_mul_of_nonneg_left (hc e he ξ hx).2 (pow_nonneg hinv 3)
      _ ≤ (η⁻¹ + (η⁻¹) ^ 3 * C) * sourcePolynomialBase ε t e ξ ^ N := by
        nlinarith only [mul_nonneg hinv hB0]

def physicalOrdinaryInverseRoot (ε : ℝ≥0) (t l u σ : ℝ)
    (r : Point d) (j : Fin d) (y : Point d) : ℂ :=
  (Complex.sqrt (physicalOrdinaryDenominator ε t l u σ r j y))⁻¹

def physicalCentralInverseRoot (ε : ℝ≥0) (t : ℝ) (r : Point d) (z : ℂ)
    (y : Point d) : ℂ :=
  (Complex.sqrt (physicalCentralDenominator ε t r z y))⁻¹

theorem physicalOrdinaryDenominator_re_lower (ε : ℝ≥0) {δ t l u σ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (y : Point d) :
    (δ / 2) ^ 2 ≤ (physicalOrdinaryDenominator ε t l u σ r j y).re := by
  have h := (ordinaryFrozenDenominator_upper_bounds ε hδ hδt hl hε hεδ r
    (momentumToFrequency y) hr j hσ hu huε).1
  have hY := hδt.trans (frozenDSymbol_ge ε t r (momentumToFrequency y) hr)
  rw [← physicalOrdinaryDenominator_literal, physicalMomentum_momentumToFrequency] at h
  nlinarith only [h, hY, hδ]

theorem physicalCentralDenominator_re_lower (ε : ℝ≥0) {δ t s : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (u : ℝ) (y : Point d) :
    δ ^ 2 ≤ (physicalCentralDenominator ε t r ((s : ℂ) + Complex.I * u) y).re := by
  have h := centralFrozenDenominator_upper_re_lower ε t r (momentumToFrequency y) hs u
  have hY := hδt.trans (frozenDSymbol_ge ε t r (momentumToFrequency y) hr)
  rw [← physicalCentralDenominator_literal, physicalMomentum_momentumToFrequency] at h
  nlinarith only [h, hY, hδ]

theorem contDiff_physicalOrdinaryInverseRoot (ε : ℝ≥0) {δ t l u σ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) :
    ContDiff ℝ 1 (physicalOrdinaryInverseRoot ε t l u σ r j) :=
  contDiff_inversePrincipalRoot_physical (contDiff_physicalOrdinaryDenominator ε t l u σ r j)
    (fun y => (by positivity : (0 : ℝ) < (δ / 2) ^ 2).trans_le
      (physicalOrdinaryDenominator_re_lower ε hδ hδt hl hε hεδ r hr j hσ hu huε y))

theorem contDiff_physicalCentralInverseRoot (ε : ℝ≥0) {δ t s : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (u : ℝ) :
    ContDiff ℝ 1 (physicalCentralInverseRoot ε t r ((s : ℂ) + Complex.I * u)) :=
  contDiff_inversePrincipalRoot_physical (contDiff_physicalCentralDenominator ε t r _)
    (fun y => (sq_pos_of_pos hδ).trans_le
      (physicalCentralDenominator_re_lower ε hδ hδt hs r hr u y))

theorem complexSourcePolynomialControl_ordinaryInverseRoot (hd : 2 ≤ d) (ε : ℝ≥0)
    {δ t T l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) :
    ComplexSourcePolynomialControl ε t 2
      ((δ / 2)⁻¹ + ((δ / 2)⁻¹) ^ 3 * sourceOrdinaryDenominatorConstant ε T)
        (physicalOrdinaryInverseRoot ε t l u σ r j) :=
  (complexSourcePolynomialControl_ordinaryDenominator hd ε (hδ.le.trans hδt) htT
    (hε.trans (by norm_num)) hl hl2 hu.le r hr j hσ huε).inversePrincipalRoot
      ((contDiff_physicalOrdinaryDenominator ε t l u σ r j).differentiable (by norm_num))
      (by unfold sourceOrdinaryDenominatorConstant
          exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (mul_nonneg (by norm_num) (add_nonneg zero_le_one centralCutoffLipschitzBound.coe_nonneg)))
      (by linarith)
      (physicalOrdinaryDenominator_re_lower ε hδ hδt hl hε hεδ r hr j hσ hu huε)

theorem complexSourcePolynomialControl_centralInverseRoot (hd : 2 ≤ d) (ε : ℝ≥0)
    {δ t T s : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hε : (ε : ℝ) ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    ComplexSourcePolynomialControl ε t 2
      (δ⁻¹ + (δ⁻¹) ^ 3 * sourceCentralDenominatorConstant ε T)
        (physicalCentralInverseRoot ε t r ((s : ℂ) + Complex.I * u)) := by
  have hz : ‖(s : ℂ) + Complex.I * u‖ ≤ 3 := by
    calc
      _ ≤ ‖(s : ℂ)‖ + ‖Complex.I * u‖ := norm_add_le _ _
      _ = s + |u| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs]
      _ ≤ _ := by linarith only [hs2, hu]
  exact (complexSourcePolynomialControl_centralDenominator hd ε (hδ.le.trans hδt) htT
    hε r hr _ hz).inversePrincipalRoot
      ((contDiff_physicalCentralDenominator ε t r _).differentiable (by norm_num))
      (by unfold sourceCentralDenominatorConstant
          exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (mul_nonneg (by norm_num) (add_nonneg zero_le_one centralCutoffLipschitzBound.coe_nonneg)))
      hδ (physicalCentralDenominator_re_lower ε hδ hδt hs r hr u)

theorem physicalOrdinaryInverseRoot_symbol (ε : ℝ≥0) {δ t l u σ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (ξ : Point d) :
    physicalOrdinaryInverseRoot ε t l u σ r j (physicalMomentum ξ) =
      (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hu huε).symbol ξ := by
  unfold physicalOrdinaryInverseRoot
  rw [physicalOrdinaryDenominator_literal]
  rfl

theorem physicalCentralInverseRoot_symbol (ε : ℝ≥0) {δ t s : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (u : ℝ) (ξ : Point d) :
    physicalCentralInverseRoot ε t r ((s : ℂ) + Complex.I * u) (physicalMomentum ξ) =
      (centralUpperInverseRootSymbol ε hδ hδt hs r hr u).symbol ξ := by
  unfold physicalCentralInverseRoot
  rw [physicalCentralDenominator_literal]
  rfl

end HighDimensionalNeumannPolya
