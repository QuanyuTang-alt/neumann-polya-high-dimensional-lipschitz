module

public import HighDimensionalNeumannPolya.ShiftedMomentDifference
public import HighDimensionalNeumannPolya.GaussianHighRegularizationTail
public import HighDimensionalNeumannPolya.AnalyticDenominatorNorm

/-! Control of the Gaussian tilt and the translation by a fixed,
dimension-independent exponential moment. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def gaussianShift (ε : ℝ≥0) (r y : Point d) := gaussianFrozenDenominator ε 0 r y

theorem gaussianFrozenDenominator_eq_add (ε : ℝ≥0) (t : ℝ) (r y : Point d) :
    gaussianFrozenDenominator ε t r y = t + gaussianShift ε r y := by
  unfold gaussianShift gaussianFrozenDenominator frozenDSymbol
  ring

theorem physicalRegularization_one_mul (ε : ℝ≥0) (y : Point d) :
    physicalRegularization ε y = (ε : ℝ) * physicalRegularization 1 y := by
  simpa only [mul_one] using physicalRegularization_mul ε 1 y

theorem gaussianShift_bounds {ε : ℝ≥0} (he : (ε : ℝ) ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (y : Point d) :
    let G := physicalRegularization 1 y
    let g := physicalRegularization ε y
    0 ≤ G ∧ 0 ≤ g ∧ g ≤ G ∧ g ≤ ε * Real.exp G ∧
      0 ≤ gaussianShift ε r y ∧ gaussianShift ε r y ≤ 4 * ε * Real.exp G := by
  have hG : 0 ≤ physicalRegularization 1 y := regularization_nonneg _ _
  have h1 := Real.add_one_le_exp (physicalRegularization 1 y)
  have hg := physicalRegularization_one_mul ε y
  have h := frozenDSymbol_regularization_upper ε 0 r (momentumToFrequency y) hr
  change gaussianShift ε r y ≤ 0 + 11/10 * physicalRegularization ε y + 4 * (ε : ℝ)^2 at h
  refine ⟨hG, regularization_nonneg _ _, hg.le.trans (mul_le_of_le_one_left hG he),
    hg.le.trans (mul_le_mul_of_nonneg_left (by linarith only [h1]) ε.coe_nonneg),
    gaussianFrozenDenominator_ge ε le_rfl r hr y, ?_⟩
  rw [hg] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left h1 ε.coe_nonneg,
    mul_nonneg ε.coe_nonneg hG, mul_le_mul_of_nonneg_left he ε.coe_nonneg]

theorem weight_exp_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp x - 1| ≤ x * Real.exp x := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith

theorem weighted_shift_error {G g h e K B δ ε u v : ℝ}
    (hG : 0 ≤ G) (hg : 0 ≤ g) (hgG : g ≤ G) (hge : g ≤ e * Real.exp G)
    (hh : 0 ≤ h) (hhe : h ≤ 4 * e * Real.exp G) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hδ : 0 < δ) (hε : 0 < ε)
    (hu : |u| ≤ K * (1+h)^2 * B) (hv : |v| ≤ K * B)
    (hclose : h ≤ δ → |u - v| ≤ ε * B) :
    |Real.exp g * u - v| ≤ (ε + (104 * K / δ + K)*e) * Real.exp (4*G) * B := by
  let A := Real.exp G
  have ha : 1 ≤ A := Real.one_le_exp hG
  have ha₀ : 0 < A := Real.exp_pos G
  have hexp : Real.exp g ≤ A := Real.exp_le_exp.mpr hgG
  have hhi : 1+h ≤ 5*A := by
    have h := mul_le_mul_of_nonneg_right he1 ha₀.le
    change _ ≤ 4*e*A at hhe
    linarith
  have hv' : |v| ≤ K*A^2*B :=
    hv.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK (one_le_pow₀ ha)) hB)
  have hu' : |u| ≤ K*(5*A)^2*B :=
    hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hhi _) hK) hB)
  have hd : |u-v| ≤ (ε + (104*K/δ)*e) * A^3 * B := by
    rcases le_total h δ with hs|hs
    · refine (hclose hs).trans (mul_le_mul_of_nonneg_right ?_ hB)
      exact (le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha))
    · have hds : δ ≤ 4*e*A := hs.trans hhe
      calc
        _ ≤ |u|+|v| := abs_sub _ _
        _ ≤ K*(5*A)^2*B + K*A^2*B := add_le_add hu' hv'
        _ = 26*K*A^2*B * δ / δ := by field_simp; ring
        _ ≤ 26*K*A^2*B * (4*e*A) / δ := by gcongr
        _ = (104*K/δ*e)*A^3*B := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hε.le
  have hm : |Real.exp g-1| ≤ e*A^2 :=
    (weight_exp_sub_one_le hg).trans ((mul_le_mul hge hexp (Real.exp_pos _).le
      (mul_nonneg he ha₀.le)).trans_eq (by ring))
  have h4 : Real.exp (4*G) = A^4 := by
    simpa only [Nat.cast_ofNat] using Real.exp_nat_mul G 4
  rw [h4, show Real.exp g*u-v = Real.exp g*(u-v)+(Real.exp g-1)*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (add_le_add (mul_le_mul hexp hd (abs_nonneg _) ha₀.le)
    (mul_le_mul hm hv' (abs_nonneg _) (by positivity))).trans_eq (by ring)

end HighDimensionalNeumannPolya
