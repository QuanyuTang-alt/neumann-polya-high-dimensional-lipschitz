module

public import HighDimensionalNeumannPolya.ContinuedSourceControl
public import HighDimensionalNeumannPolya.ScalarRelativeMultiplier

/-!
The signed scalar numerator m = 2 X h - h² and the literal angular
multiplier nu = (b D_*^{-1})² m. The original unnormalized root k and
the physical momentum derivative are retained throughout.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalSignedScalarNumerator (ε : ℝ≥0) (a t : ℝ) (y : Point d) : ℝ :=
  2 * physicalXSymbol ε ((d : ℝ) / 2) t y * physicalSourceH ε a t y -
    physicalSourceH ε a t y ^ 2

theorem physicalSignedScalarNumerator_literal (ε : ℝ≥0) (a t : ℝ) (ξ : Point d) :
    physicalSignedScalarNumerator ε a t (physicalMomentum ξ) =
      2 * frozenXSymbol ε ((d : ℝ) / 2) t ξ *
        FrozenTrial.cutoffH a (frozenXSymbol ε ((d : ℝ) / 2) t ξ) -
      FrozenTrial.cutoffH a (frozenXSymbol ε ((d : ℝ) / 2) t ξ) ^ 2 := by
  rw [physicalSignedScalarNumerator, physicalXSymbol_physicalMomentum,
    physicalSourceH_literal]

theorem contDiff_physicalSourceH (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ContDiff ℝ 1 (physicalSourceH (d := d) ε a t) :=
  (contDiff_physicalRootSymbol ε ha t).mul (contDiff_physicalRootSymbol ε ha t)

theorem contDiff_physicalSignedScalarNumerator (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ) :
    ContDiff ℝ 1 (physicalSignedScalarNumerator (d := d) ε a t) :=
  ((contDiff_const.mul (contDiff_physicalXSymbol ε _ t)).mul
    (contDiff_physicalSourceH ε ha t)).sub ((contDiff_physicalSourceH ε ha t).pow 2)

def sourceSignedNumeratorConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) : ℝ :=
  let Cx := 1 + (40 * (ε : ℝ) + 2)
  let Ch := 2 * sourcePhysicalRootConstant ε a ha ^ 2
  8 * Cx * Ch + (2 * Ch) ^ 2

theorem sourceSignedNumeratorConstant_nonneg (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    0 ≤ sourceSignedNumeratorConstant ε a ha := by
  unfold sourceSignedNumeratorConstant
  positivity

theorem complexSourcePolynomialControl_signedNumerator (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ) :
    ComplexSourcePolynomialControl (d := d) ε t 4 (sourceSignedNumeratorConstant ε a ha)
      (fun y => (physicalSignedScalarNumerator ε a t y : ℂ)) := by
  let Cx := 1 + (40 * (ε : ℝ) + 2)
  let Ch := 2 * sourcePhysicalRootConstant ε a ha ^ 2
  have hCx : 0 ≤ Cx := by dsimp only [Cx]; positivity
  have hCh : 0 ≤ Ch := by dsimp only [Ch]; positivity
  have hXdiff := Complex.ofRealCLM.differentiable.comp
    ((contDiff_physicalXSymbol (d := d) ε ((d : ℝ) / 2) t (n := 1)).differentiable
      (by norm_num))
  have hHdiff := Complex.ofRealCLM.differentiable.comp
    ((contDiff_physicalSourceH (d := d) ε ha t).differentiable (by norm_num))
  have hX := (sourcePolynomialControl_X (d := d) ε t).ofReal
    ((contDiff_physicalXSymbol ε _ t (n := 1)).differentiable (by norm_num))
  have hH := (sourcePolynomialControl_h (d := d) ε ha t).ofReal
    ((contDiff_physicalSourceH ε ha t).differentiable (by norm_num))
  have hprod := hX.mul hXdiff hHdiff hCx hCh hH
  have htwo := complexSourcePolynomialControl_const (d := d) ε t (2 : ℂ)
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
  have hleft := htwo.mul (differentiable_const (2 : ℂ)) (hXdiff.mul hHdiff)
    (by norm_num) (by positivity : 0 ≤ 2 * Cx * Ch) hprod
  have hleft' := hleft.mono_degree (by positivity : 0 ≤ 2 * 2 * (2 * Cx * Ch))
    (by decide : 0 + (1 + 2) ≤ 4)
  have hright := hH.pow hHdiff hCh 2
  have h := hleft'.sub hright
    ((differentiable_const (2 : ℂ)).mul (hXdiff.mul hHdiff)) (hHdiff.pow 2)
  convert h using 1
  · dsimp only [sourceSignedNumeratorConstant, Cx, Ch]
    ring
  · ext y
    simp only [physicalSignedScalarNumerator, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_pow, Pi.mul_apply, Function.comp_apply,
      Complex.ofRealCLM_apply]
    ring

theorem physicalSignedScalarNumerator_supported (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ) :
    PhysicalSourceSupported (d := d) ε t (physicalSignedScalarNumerator ε a t) := by
  intro y hy
  have hk : physicalRootSymbol ε a t y = 0 :=
    FrozenTrial.cutoffRoot_zero ha (by
      change physicalXSymbol ε ((d : ℝ) / 2) t y ≤ _
      linarith only [hy, ha])
  simp only [physicalSignedScalarNumerator, physicalSourceH, hk, mul_zero,
    zero_pow (by decide : 2 ≠ 0), sub_zero]

def physicalSignedNu (b : Point d → ℝ) (J : Point d → ℂ)
    (ε : ℝ≥0) (a t : ℝ) (y : Point d) : ℂ :=
  ((b y : ℂ) * J y) ^ 2 * (physicalSignedScalarNumerator ε a t y : ℂ)

theorem contDiff_physicalSignedNu {b : Point d → ℝ} {J : Point d → ℂ}
    (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (hb : ContDiff ℝ 1 b) (hJ : ContDiff ℝ 1 J) :
    ContDiff ℝ 1 (physicalSignedNu b J ε a t) :=
  ((Complex.ofRealCLM.contDiff.comp hb).mul hJ).pow 2 |>.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_physicalSignedScalarNumerator ε ha t))

theorem complexSourcePolynomialControl_realAngular {b : Point d → ℝ}
    (ε : ℝ≥0) (t : ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : Differentiable ℝ b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M) :
    ComplexSourcePolynomialControl ε t 0 (1 + M) (fun y => (b y : ℂ)) := by
  apply SourcePolynomialControl.ofReal _ hb
  intro e he ξ _
  simp only [pow_zero, mul_one]
  constructor
  · exact (hv _).trans (by linarith only [hM])
  · have h := ContinuousLinearMap.le_opNorm (fderiv ℝ b (physicalMomentum ξ)) e
    rw [he, mul_one, Real.norm_eq_abs] at h
    exact (h.trans (hd _)).trans (by linarith)

def sourceSignedNuConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (M C : ℝ) : ℝ :=
  2 * (2 * (2 * (1 + M) * C)) ^ 2 * sourceSignedNumeratorConstant ε a ha

theorem complexSourcePolynomialControl_signedNu {b : Point d → ℝ} {J : Point d → ℂ}
    (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ) {M C : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hb : Differentiable ℝ b) (hJ : Differentiable ℝ J)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hc : ComplexSourcePolynomialControl ε t N C J) :
    ComplexSourcePolynomialControl ε t (2 * N + 4)
      (sourceSignedNuConstant ε a ha M C) (physicalSignedNu b J ε a t) := by
  have hB := complexSourcePolynomialControl_realAngular ε t hM hb hv hd
  have hBdiff := Complex.ofRealCLM.differentiable.comp hb
  have hprod := hB.mul hBdiff hJ (by linarith : 0 ≤ 1 + M) hC hc
  have hpow := hprod.pow (hBdiff.mul hJ) (by positivity : 0 ≤ 2 * (1 + M) * C) 2
  have hm := complexSourcePolynomialControl_signedNumerator (d := d) ε ha t
  have h := hpow.mul ((hBdiff.mul hJ).pow 2)
    (Complex.ofRealCLM.differentiable.comp
      ((contDiff_physicalSignedScalarNumerator ε ha t).differentiable
        (by norm_num))) (by positivity : 0 ≤ (2 * (2 * (1 + M) * C)) ^ 2)
    (sourceSignedNumeratorConstant_nonneg ε ha) hm
  change ComplexSourcePolynomialControl ε t (2 * N + 4)
    (2 * (2 * (2 * (1 + M) * C)) ^ 2 * sourceSignedNumeratorConstant ε a ha)
      (fun y => ((b y : ℂ) * J y) ^ 2 * (physicalSignedScalarNumerator ε a t y : ℂ))
  simpa only [Nat.zero_add, Function.comp_apply,
    Complex.ofRealCLM_apply] using h

theorem physicalSignedNu_supported {b : Point d → ℝ} {J : Point d → ℂ}
    (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ComplexPhysicalSourceSupported ε t (physicalSignedNu b J ε a t) := by
  intro y hy
  simp only [physicalSignedNu, physicalSignedScalarNumerator_supported ε ha t y hy,
    Complex.ofReal_zero, mul_zero]

theorem physicalSignedNu_bandSupported {b : Point d → ℝ} {J : Point d → ℂ}
    (ε : ℝ≥0) (a t : ℝ) {s : Finset (Fin d)} (hb : PhysicalBandSupported s b) :
    ComplexPhysicalBandSupported s (physicalSignedNu b J ε a t) := by
  intro y hy
  simp only [physicalSignedNu, hb y hy, Complex.ofReal_zero, zero_mul,
    zero_pow (by decide : 2 ≠ 0)]

theorem physicalSignedNu_inverseRoot_eq {b : Point d → ℝ} {q : Point d → ℂ}
    (ε : ℝ≥0) (a t : ℝ) (y : Point d) :
    physicalSignedNu b (fun z => (Complex.sqrt (q z))⁻¹) ε a t y =
      ((b y ^ 2 * physicalSignedScalarNumerator ε a t y : ℝ) : ℂ) / q y := by
  simp only [physicalSignedNu, mul_pow, inv_pow, principalRoot_square,
    Complex.ofReal_mul, Complex.ofReal_pow, div_eq_mul_inv]
  ring

end HighDimensionalNeumannPolya
