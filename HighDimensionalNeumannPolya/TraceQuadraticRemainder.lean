module

public import HighDimensionalNeumannPolya.TraceSupportLine
public import HighDimensionalNeumannPolya.TruncatedMomentTaylor

/-! Second-order upper estimate on a diagonal of a spectral test. -/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open FrozenTrial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {A : H →L[ℂ] H}

theorem realDiagonal_quadratic_remainder (hc : IsTraceClass A) (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Continuous f) {r w L : ℝ}
    (ht : ∀ x, f x ≤ f r + w * (x - r) + L * (x - r) ^ 2)
    {u : H} (hu : ‖u‖ = 1) :
    realDiagonal (realTestOperator f A) u ≤
      f r + w * (realDiagonal A u - r) + L * ‖A u - (r : ℂ) • u‖ ^ 2 := by
  let e := hc.eigenbasis hA
  have hx := hasSum_realDiagonal_eigen e.b A hA.isSymmetric e.val e.eigen u
  have hu' := hilbertBasis_hasSum_norm_inner_sq e.b u
  rw [hu, one_pow] at hu'
  have hfx := hasSum_realDiagonal_eigen e.b (realTestOperator f A)
    (realTestOperator_selfAdjoint f A).isSymmetric (fun i => f (e.val i))
    (fun i => cfc_apply_eigenvector (f := fun z : ℂ => (f z.re : ℂ)) hA
      (e.eigen i) (e.b.orthonormal.ne_zero i) (by fun_prop)) u
  have hsq : HasSum (fun i => (e.val i - r) ^ 2 * ‖⟪e.b i, u⟫_ℂ‖ ^ 2)
      (‖A u - (r : ℂ) • u‖ ^ 2) := by
    refine (hilbertBasis_hasSum_norm_inner_sq e.b _).congr_fun fun i => ?_
    rw [inner_sub_right, ← symmetric_inner_eq hA.isSymmetric, e.eigen, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, ← sub_mul, ← Complex.ofReal_sub,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hupp := ((hu'.mul_left (f r)).add ((hx.sub (hu'.mul_left r)).mul_left w)).add
    (hsq.mul_left L)
  simp only [mul_one] at hupp
  refine hasSum_le (fun i => ?_) hfx hupp
  simpa only [add_mul, sub_mul, mul_assoc] using
    (mul_le_mul_of_nonneg_right (ht (e.val i)) (sq_nonneg ‖⟪e.b i, u⟫_ℂ‖))

theorem truncatedMoment_upper (q a x : ℝ) :
    truncatedMoment q x ≤ truncatedMoment q a + momentSlope q a * (x - a) +
      (transitionDerivativeBound / q ^ 2) * (x - a) ^ 2 := by
  have h : (momentSlope q x - momentSlope q a) * (x - a) ≤
      transitionDerivativeBound / q ^ 2 * (x - a) ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (momentSlope_abs_sub_le q x a)
      (abs_nonneg _)).trans_eq ?_
    rw [show ∀ z r c : ℝ, c * (z / r) * z = c / r * z ^ 2 by intros; ring, sq_abs]
  linarith only [h, truncatedMoment_tangent q x a]

theorem momentSlope_le_div {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) :
    momentSlope T (a ^ 2) ≤ a / T := by
  rcases le_total a T with h|h
  · rw [momentSlope_zero hT (by nlinarith only [sq_nonneg T, pow_le_pow_left₀ ha h 2])]
    exact div_nonneg ha hT.le
  exact (momentSlope_le _ _).trans ((one_le_div hT).mpr h)

def momentSlopeConstant : ℝ := 1 + 6 * transitionDerivativeBound

theorem momentSlopeConstant_pos : 0 < momentSlopeConstant := by
  have h := transitionDerivativeBound_pos
  unfold momentSlopeConstant
  positivity

theorem momentSlope_increase_le {T a b : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hab : a ≤ b) :
    momentSlope T (b ^ 2) - momentSlope T (a ^ 2) ≤
      momentSlopeConstant / T * (b - a) := by
  have hD := transitionDerivativeBound_pos
  have hL : 0 ≤ momentSlopeConstant / T := div_nonneg momentSlopeConstant_pos.le hT.le
  by_cases h : b - a ≥ T
  · have h1 : 1 ≤ momentSlopeConstant := by unfold momentSlopeConstant; linarith
    have hl := mul_le_mul_of_nonneg_left h hL
    rw [div_mul_cancel₀ _ hT.ne'] at hl
    linarith only [h1, hl, momentSlope_le T (b ^ 2), momentSlope_nonneg T (a ^ 2)]
  by_cases h' : 2 * T ≤ a
  · rw [momentSlope_one (y := a ^ 2) hT (by nlinarith only [pow_le_pow_left₀ (by positivity) h' 2, sq_nonneg T])]
    exact (sub_nonpos.mpr (momentSlope_le _ _)).trans (mul_nonneg hL (sub_nonneg.mpr hab))
  refine (le_abs_self _).trans ((momentSlope_abs_sub_le T _ _).trans ?_)
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab 2)), sq_sub_sq]
  have hs : transitionDerivativeBound * (b + a) / T ^ 2 ≤ momentSlopeConstant / T := by
    rw [div_le_div_iff₀ (by positivity) hT]
    have ht := mul_le_mul_of_nonneg_left (show b + a ≤ 6 * T by linarith) hD.le
    unfold momentSlopeConstant
    nlinarith only [mul_le_mul_of_nonneg_right ht hT.le, sq_nonneg T]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hab))

end HighDimensionalNeumannPolya
