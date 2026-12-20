module

public import HighDimensionalNeumannPolya.ComplexSourceControl
public import HighDimensionalNeumannPolya.PhysicalPrincipalRoot
public import HighDimensionalNeumannPolya.AnalyticDenominatorNorm

/-!
The literal ordinary and central continued denominators in physical
momentum variables. Their polynomial bounds include actual unit
directional derivatives and are uniform in all admissible translations.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalFrozenD (ε : ℝ≥0) (t : ℝ) (r y : Point d) : ℝ :=
  t + physicalRegularization ε y + 2 * ⟪y, r⟫_ℝ + ‖r‖ ^ 2

theorem physicalFrozenD_physicalMomentum (ε : ℝ≥0) (t : ℝ) (r ξ : Point d) :
    physicalFrozenD ε t r (physicalMomentum ξ) = frozenDSymbol ε t r ξ := by
  unfold physicalFrozenD frozenDSymbol
  rw [physicalRegularization_physicalMomentum]

theorem contDiff_physicalFrozenD (ε : ℝ≥0) (t : ℝ) (r : Point d) {n : ℕ∞} :
    ContDiff ℝ n (physicalFrozenD ε t r) := by
  unfold physicalFrozenD
  exact ((contDiff_const.add (contDiff_physicalRegularization ε)).add
    (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))).add contDiff_const

theorem physicalFrozenD_lipschitz (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    LipschitzWith (44 * ε) (physicalFrozenD ε t r) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have h := frozenDSymbol_sub_le ε t r (momentumToFrequency y) (momentumToFrequency z) hr
  have he : physicalMomentum (momentumToFrequency y - momentumToFrequency z) = y - z := by
    rw [physicalMomentum, smul_sub, ← physicalMomentum, ← physicalMomentum,
      physicalMomentum_momentumToFrequency, physicalMomentum_momentumToFrequency]
  rw [he] at h
  have hD (y : Point d) :
      frozenDSymbol ε t r (momentumToFrequency y) = physicalFrozenD ε t r y := by
    unfold frozenDSymbol physicalFrozenD physicalRegularization
    rw [physicalMomentum_momentumToFrequency]
  simpa only [hD, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs,
    NNReal.coe_mul, NNReal.coe_ofNat] using h

def sourceDConstant (ε : ℝ≥0) (T : ℝ) : ℝ := T + 6 + 44 * ε

theorem sourcePolynomialControl_D (ε : ℝ≥0) {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (hε : (ε : ℝ) ≤ 1)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    SourcePolynomialControl ε t 1 (sourceDConstant ε T) (physicalFrozenD ε t r) := by
  intro e he ξ _
  let B := sourcePolynomialBase ε t e ξ
  have hB : 1 ≤ B := sourcePolynomialBase_one_le ε t e ξ
  have hgB : regularization ε ξ ≤ B := by
    dsimp only [B, sourcePolynomialBase]
    linarith only [le_max_right (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0, abs_nonneg ⟪physicalMomentum ξ, e⟫_ℝ]
  have hεsq : (ε : ℝ) ^ 2 ≤ 1 := by nlinarith only [ε.coe_nonneg, hε]
  have hY : 0 ≤ frozenDSymbol ε t r ξ := ht.trans (frozenDSymbol_ge ε t r ξ hr)
  have hYup := frozenDSymbol_regularization_upper ε t r ξ hr
  have hTB := mul_le_mul_of_nonneg_left hB
    (by linarith only [ht, htT] : 0 ≤ T + 4)
  have hval : frozenDSymbol ε t r ξ ≤ (T + 6) * B := by
    have hg := regularization_nonneg ε ξ
    nlinarith only [hYup, hεsq, htT, hTB, hgB, hg]
  have hd := ContinuousLinearMap.le_opNorm (fderiv ℝ (physicalFrozenD ε t r)
    (physicalMomentum ξ)) e
  rw [he, mul_one, Real.norm_eq_abs] at hd
  have hdn := norm_fderiv_le_of_lipschitz ℝ (physicalFrozenD_lipschitz ε t r hr)
    (x₀ := physicalMomentum ξ)
  simp only [NNReal.coe_mul, NNReal.coe_ofNat] at hdn
  have hεB := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 44 * (ε : ℝ))
  simp only [pow_one]
  constructor
  · rw [physicalFrozenD_physicalMomentum, abs_of_nonneg hY]
    exact hval.trans (by
      change _ ≤ (T + 6 + 44 * ε) * B
      nlinarith only [mul_nonneg (by positivity : 0 ≤ 44 * (ε : ℝ)) (by linarith : 0 ≤ B)])
  · exact (hd.trans hdn).trans (by
      change _ ≤ (T + 6 + 44 * ε) * B
      nlinarith only [hεB, hTB, ht, htT, hB])

def physicalOrdinaryShiftTerm (u σ : ℝ) (r : Point d) (j : Fin d) (y : Point d) : ℝ :=
  u * σ * (y j + r j)

theorem contDiff_physicalOrdinaryShiftTerm (u σ : ℝ) (r : Point d) (j : Fin d) {n : ℕ∞} :
    ContDiff ℝ n (physicalOrdinaryShiftTerm u σ r j) := by
  unfold physicalOrdinaryShiftTerm
  exact contDiff_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j : Point d →L[ℝ] ℝ).contDiff.add contDiff_const)

theorem physicalOrdinaryShiftTerm_lipschitz {u σ : ℝ} (hu : 0 ≤ u) (hσ : |σ| = 1)
    (r : Point d) (j : Fin d) :
    LipschitzWith (⟨u, hu⟩ : ℝ≥0) (physicalOrdinaryShiftTerm u σ r j) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [Real.dist_eq, dist_eq_norm]
  change |u * σ * (y j + r j) - u * σ * (z j + r j)| ≤ u * ‖y - z‖
  rw [show u * σ * (y j + r j) - u * σ * (z j + r j) =
    u * σ * ((y - z) j) by simp only [PiLp.sub_apply]; ring,
    abs_mul, abs_mul, abs_of_nonneg hu, hσ, mul_one]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) j) hu

theorem sourcePolynomialControl_ordinaryShift (ε : ℝ≥0) (t : ℝ)
    {u σ : ℝ} (hε : (ε : ℝ) ≤ 1) (hu : 0 ≤ u)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (huε : u ≤ ε * decayWeight j.val) :
    SourcePolynomialControl ε t 1 (1 + ε) (physicalOrdinaryShiftTerm u σ r j) := by
  intro e he ξ _
  let B := sourcePolynomialBase ε t e ξ
  have hB : 1 ≤ B := sourcePolynomialBase_one_le ε t e ξ
  have huε' : u ≤ ε := huε.trans
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg)
  have hrε : |r j| ≤ ε := (hr j).trans
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg)
  have hεsq : (ε : ℝ) ^ 2 ≤ 1 := by nlinarith only [ε.coe_nonneg, hε]
  have hcoord := regularization_coordinate_lower ε ξ j
  have hprod : u * (|physicalMomentum ξ j| + |r j|) ≤ regularization ε ξ / 20 + 1 := by
    have h₁ := mul_le_mul_of_nonneg_right huε (abs_nonneg (physicalMomentum ξ j))
    have h₂ := mul_le_mul huε' hrε (abs_nonneg _) ε.coe_nonneg
    nlinarith only [h₁, h₂, hcoord, hεsq]
  have hval : |physicalOrdinaryShiftTerm u σ r j (physicalMomentum ξ)| ≤ B := by
    unfold physicalOrdinaryShiftTerm
    rw [abs_mul, abs_mul, abs_of_nonneg hu, hσ, mul_one]
    have hb : regularization ε ξ / 20 + 1 ≤ B := by
      dsimp only [B, sourcePolynomialBase]
      linarith only [regularization_nonneg ε ξ,
        le_max_right (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0, abs_nonneg ⟪physicalMomentum ξ, e⟫_ℝ]
    exact ((mul_le_mul_of_nonneg_left (abs_add_le _ _) hu).trans hprod).trans hb
  have hd := ContinuousLinearMap.le_opNorm
    (fderiv ℝ (physicalOrdinaryShiftTerm u σ r j) (physicalMomentum ξ)) e
  rw [he, mul_one, Real.norm_eq_abs] at hd
  have hdn := norm_fderiv_le_of_lipschitz ℝ (physicalOrdinaryShiftTerm_lipschitz hu hσ r j)
    (x₀ := physicalMomentum ξ)
  have hεB := mul_le_mul_of_nonneg_left hB ε.coe_nonneg
  simp only [pow_one]
  constructor
  · exact hval.trans (by nlinarith only [hεB, ε.coe_nonneg])
  · exact ((hd.trans hdn).trans huε').trans (by nlinarith only [hεB, hB])

def physicalOrdinaryLinear (ε : ℝ≥0) (t u σ : ℝ) (r : Point d) (j : Fin d)
    (y : Point d) : ℂ :=
  (physicalFrozenD ε t r y : ℂ) + (-u ^ 2 : ℝ) +
    (2 * Complex.I) * (physicalOrdinaryShiftTerm u σ r j y : ℂ)

def physicalOrdinaryDenominator (ε : ℝ≥0) (t l u σ : ℝ) (r : Point d)
    (j : Fin d) (y : Point d) : ℂ :=
  physicalOrdinaryLinear ε t u σ r j y * physicalOrdinaryLinear ε t u σ r j y +
    (l : ℂ) * (physicalCentralCutoff ((d : ℝ) / 2) y : ℂ)

def physicalCentralDenominator (ε : ℝ≥0) (t : ℝ) (r : Point d) (z : ℂ)
    (y : Point d) : ℂ :=
  (physicalFrozenD ε t r y : ℂ) * (physicalFrozenD ε t r y : ℂ) +
    z * (physicalCentralCutoff ((d : ℝ) / 2) y : ℂ)

theorem physicalOrdinaryDenominator_literal (ε : ℝ≥0) (t l u σ : ℝ)
    (r ξ : Point d) (j : Fin d) :
    physicalOrdinaryDenominator ε t l u σ r j (physicalMomentum ξ) =
      ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ (Complex.I * u) := by
  unfold physicalOrdinaryDenominator physicalOrdinaryLinear physicalOrdinaryShiftTerm
  rw [physicalFrozenD_physicalMomentum]
  unfold ordinaryFrozenDenominatorPolynomial ordinaryDenominatorPolynomial
  push_cast
  rw [mul_pow]
  rw [show (Complex.I : ℂ) ^ 2 = -1 by norm_num]
  ring

theorem physicalCentralDenominator_literal (ε : ℝ≥0) (t : ℝ)
    (r ξ : Point d) (z : ℂ) :
    physicalCentralDenominator ε t r z (physicalMomentum ξ) =
      centralFrozenDenominatorPolynomial ε t r ξ z := by
  unfold physicalCentralDenominator
  rw [physicalFrozenD_physicalMomentum]
  unfold centralFrozenDenominatorPolynomial centralDenominatorPolynomial
  push_cast
  ring

theorem contDiff_physicalOrdinaryLinear (ε : ℝ≥0) (t u σ : ℝ) (r : Point d)
    (j : Fin d) :
    ContDiff ℝ 1 (physicalOrdinaryLinear ε t u σ r j) := by
  unfold physicalOrdinaryLinear
  exact (((Complex.ofRealCLM.contDiff).comp (contDiff_physicalFrozenD ε t r)).add
    contDiff_const).add (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_physicalOrdinaryShiftTerm u σ r j)))

theorem contDiff_physicalOrdinaryDenominator (ε : ℝ≥0) (t l u σ : ℝ)
    (r : Point d) (j : Fin d) :
    ContDiff ℝ 1 (physicalOrdinaryDenominator ε t l u σ r j) :=
  ((contDiff_physicalOrdinaryLinear ε t u σ r j).mul
    (contDiff_physicalOrdinaryLinear ε t u σ r j)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_physicalCentralCutoff _).of_le (by norm_num))))

theorem contDiff_physicalCentralDenominator (ε : ℝ≥0) (t : ℝ)
    (r : Point d) (z : ℂ) :
    ContDiff ℝ 1 (physicalCentralDenominator ε t r z) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_physicalFrozenD ε t r)).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_physicalFrozenD ε t r))).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_physicalCentralCutoff _).of_le (by norm_num))))

end HighDimensionalNeumannPolya
