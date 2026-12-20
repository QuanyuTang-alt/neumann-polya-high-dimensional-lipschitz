module

public import HighDimensionalNeumannPolya.CompressedResolventAnalytic
public import Mathlib.Algebra.GroupWithZero.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Tactic.Module

/-!
The two-sign identity for the manuscript's actual rational compression.
Its positivity and upper bound are consequences of adjoint squares.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def compressedQuadraticDenominator (L : K →L[ℂ] K) (a : ℝ) : K →L[ℂ] K :=
  1 + (a ^ 2 : ℂ) • (L * L)

def compressedPositiveResolvent (L : K →L[ℂ] K) (a : ℝ) : K →L[ℂ] K :=
  (a ^ 2 : ℂ) • (L * L * Ring.inverse (compressedQuadraticDenominator L a))

omit [CompleteSpace K] in
theorem signedDampedDenominator_plus_minus_factor (L : K →L[ℂ] K) (a : ℝ) :
    signedDampedDenominator L a 1 * signedDampedDenominator L a (-1) =
      compressedQuadraticDenominator L a := by
  simp only [signedDampedDenominator, compressedQuadraticDenominator, one_mul,
    neg_one_mul, Complex.ofReal_neg, mul_neg, add_mul, mul_add, mul_one,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  have hs : -(Complex.I * (a : ℂ)) * (Complex.I * (a : ℂ)) = (a ^ 2 : ℂ) := by
    calc
      _ = -(Complex.I * Complex.I) * (a : ℂ) ^ 2 := by ring
      _ = _ := by simp
  rw [hs]
  module

omit [CompleteSpace K] in
theorem signedDampedDenominator_minus_plus_factor (L : K →L[ℂ] K) (a : ℝ) :
    signedDampedDenominator L a (-1) * signedDampedDenominator L a 1 =
      compressedQuadraticDenominator L a := by
  simp only [signedDampedDenominator, compressedQuadraticDenominator, one_mul,
    neg_one_mul, Complex.ofReal_neg, mul_neg, add_mul, mul_add, mul_one,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  have hs : (Complex.I * (a : ℂ)) * -(Complex.I * (a : ℂ)) = (a ^ 2 : ℂ) := by
    calc
      _ = -(Complex.I * Complex.I) * (a : ℂ) ^ 2 := by ring
      _ = _ := by simp
  simp only [mul_neg] at hs
  rw [hs]
  module

omit [CompleteSpace K] in
theorem signedDampedDenominator_signs_commute (L : K →L[ℂ] K) (a : ℝ) :
    Commute (signedDampedDenominator L a 1) (signedDampedDenominator L a (-1)) :=
  (signedDampedDenominator_plus_minus_factor L a).trans
    (signedDampedDenominator_minus_plus_factor L a).symm

theorem compressedQuadraticDenominator_isUnit {L : K →L[ℂ] K}
    (hL : IsSelfAdjoint L) {a : ℝ} (ha : 0 ≤ a) :
    IsUnit (compressedQuadraticDenominator L a) := by
  rw [← signedDampedDenominator_plus_minus_factor]
  exact (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hL ha).1.mul
    (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hL ha).1

theorem signedDampedDenominator_adjoint {L : K →L[ℂ] K}
    (hL : IsSelfAdjoint L) (a σ : ℝ) :
    (signedDampedDenominator L a σ).adjoint = signedDampedDenominator L a (-σ) := by
  change star (signedDampedDenominator L a σ) = _
  simp only [signedDampedDenominator, star_add, star_one, star_smul,
    hL.star_eq, star_mul, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, mul_neg, mul_comm]

theorem commute_ringInverse_of_isUnit {A : Type*} [MonoidWithZero A]
    {b c : A} (h : Commute b c) (hc : IsUnit c) : Commute b (Ring.inverse c) := by
  change b * Ring.inverse c = Ring.inverse c * b
  apply hc.mul_right_cancel
  calc
    _ = b := by rw [mul_assoc, Ring.inverse_mul_cancel c hc, mul_one]
    _ = Ring.inverse c * (c * b) := by rw [← mul_assoc,
      Ring.inverse_mul_cancel c hc, one_mul]
    _ = _ := by rw [← h.eq, ← mul_assoc]

theorem signedDampedResolvent_adjoint {L : K →L[ℂ] K}
    (hL : IsSelfAdjoint L) {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    (signedDampedResolvent L a σ).adjoint = signedDampedResolvent L a (-σ) := by
  have hD := (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hL ha (σ := -σ)).1
  have hcomm : Commute L (signedDampedDenominator L a (-σ)) := by
    change L * signedDampedDenominator L a (-σ) =
      signedDampedDenominator L a (-σ) * L
    simp only [signedDampedDenominator, mul_add, add_mul, mul_one, one_mul,
      mul_smul_comm, smul_mul_assoc]
  have hi := commute_ringInverse_of_isUnit hcomm hD
  change star (signedDampedResolvent L a σ) = _
  simp only [signedDampedResolvent, star_smul, Complex.star_def, Complex.conj_ofReal,
    star_mul, hL.star_eq, ← Ring.inverse_star]
  rw [ContinuousLinearMap.star_eq_adjoint, signedDampedDenominator_adjoint hL]
  exact congrArg (fun R : K →L[ℂ] K => (a : ℂ) • R) hi.eq.symm

omit [CompleteSpace K] in
theorem compressedPositiveResolvent_eq_one_sub_inverse (L : K →L[ℂ] K)
    (a : ℝ) (hQ : IsUnit (compressedQuadraticDenominator L a)) :
    compressedPositiveResolvent L a = 1 - Ring.inverse (compressedQuadraticDenominator L a) := by
  have he := Ring.mul_inverse_cancel (compressedQuadraticDenominator L a) hQ
  simp only [compressedQuadraticDenominator, add_mul, one_mul, smul_mul_assoc] at he
  change Ring.inverse (compressedQuadraticDenominator L a) +
    compressedPositiveResolvent L a = 1 at he
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using he)

omit [CompleteSpace K] in
theorem signedDampedResolvent_mul_quadratic_plus (L : K →L[ℂ] K) (a : ℝ)
    (hP : IsUnit (signedDampedDenominator L a 1)) :
    signedDampedResolvent L a 1 * compressedQuadraticDenominator L a =
      (a : ℂ) • (L * signedDampedDenominator L a (-1)) := by
  rw [← signedDampedDenominator_plus_minus_factor]
  calc
    _ = (a : ℂ) • (L *
        (Ring.inverse (signedDampedDenominator L a 1) *
          signedDampedDenominator L a 1) * signedDampedDenominator L a (-1)) := by
      simp only [signedDampedResolvent, smul_mul_assoc, mul_assoc]
    _ = _ := by rw [Ring.inverse_mul_cancel _ hP, mul_one]

omit [CompleteSpace K] in
theorem signedDampedResolvent_mul_quadratic_minus (L : K →L[ℂ] K) (a : ℝ)
    (hM : IsUnit (signedDampedDenominator L a (-1))) :
    signedDampedResolvent L a (-1) * compressedQuadraticDenominator L a =
      (a : ℂ) • (L * signedDampedDenominator L a 1) := by
  rw [← signedDampedDenominator_minus_plus_factor]
  calc
    _ = (a : ℂ) • (L *
        (Ring.inverse (signedDampedDenominator L a (-1)) *
          signedDampedDenominator L a (-1)) * signedDampedDenominator L a 1) := by
      simp only [signedDampedResolvent, smul_mul_assoc, mul_assoc]
    _ = _ := by rw [Ring.inverse_mul_cancel _ hM, mul_one]

theorem compressedPositiveResolvent_two_sign_difference {L : K →L[ℂ] K}
    (hL : IsSelfAdjoint L) {a : ℝ} (ha : 0 ≤ a) :
    signedDampedResolvent L a (-1) - signedDampedResolvent L a 1 =
      (2 * Complex.I) • compressedPositiveResolvent L a := by
  have hP := (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hL ha (σ := 1)).1
  have hM := (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hL ha (σ := -1)).1
  have hQ := compressedQuadraticDenominator_isUnit hL ha
  apply hQ.mul_right_cancel
  rw [sub_mul, signedDampedResolvent_mul_quadratic_minus L a hM,
    signedDampedResolvent_mul_quadratic_plus L a hP]
  have hh : compressedPositiveResolvent L a * compressedQuadraticDenominator L a =
      (a ^ 2 : ℂ) • (L * L) := by
    simp only [compressedPositiveResolvent, smul_mul_assoc, mul_assoc,
      Ring.inverse_mul_cancel _ hQ, mul_one]
  rw [smul_mul_assoc, hh]
  simp only [signedDampedDenominator, one_mul, neg_one_mul, Complex.ofReal_neg,
    mul_neg, mul_add, mul_one, mul_smul_comm, smul_add, smul_smul]
  module

theorem compressedPositiveResolvent_two_sign_formula {L : K →L[ℂ] K}
    (hL : IsSelfAdjoint L) {a : ℝ} (ha : 0 ≤ a) :
    compressedPositiveResolvent L a = (2 * Complex.I)⁻¹ •
      (signedDampedResolvent L a (-1) - signedDampedResolvent L a 1) := by
  rw [compressedPositiveResolvent_two_sign_difference hL ha, smul_smul]
  rw [inv_mul_cancel₀ (by norm_num : (2 * Complex.I : ℂ) ≠ 0), one_smul]

theorem compressedPositiveResolvent_eq_adjoint_square {L : K →L[ℂ] K}
    (hL : IsSelfAdjoint L) {a : ℝ} (ha : 0 ≤ a) :
    compressedPositiveResolvent L a =
      (signedDampedResolvent L a 1).adjoint * signedDampedResolvent L a 1 := by
  have hP := (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hL ha (σ := 1)).1
  have hM := (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hL ha (σ := -1)).1
  have hcomm : Commute L (signedDampedDenominator L a (-1)) := by
    change L * signedDampedDenominator L a (-1) = signedDampedDenominator L a (-1) * L
    simp only [signedDampedDenominator, mul_add, add_mul, mul_one, one_mul,
      mul_smul_comm, smul_mul_assoc]
  have hi := commute_ringInverse_of_isUnit hcomm hM
  rw [signedDampedResolvent_adjoint hL ha]
  rw [compressedPositiveResolvent, ← signedDampedDenominator_plus_minus_factor,
    Ring.inverse_mul (Or.inl hP)]
  simp only [signedDampedResolvent, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]
  congr 1
  calc
    _ = L * (L * Ring.inverse (signedDampedDenominator L a (-1))) *
        Ring.inverse (signedDampedDenominator L a 1) := by simp only [mul_assoc]
    _ = L * (Ring.inverse (signedDampedDenominator L a (-1)) * L) *
        Ring.inverse (signedDampedDenominator L a 1) :=
      congrArg (fun R : K →L[ℂ] K => L * R *
        Ring.inverse (signedDampedDenominator L a 1)) hi.eq
    _ = _ := by simp only [mul_assoc]

theorem compressedQuadraticDenominator_inverse_nonneg {L : K →L[ℂ] K}
    (hL : IsSelfAdjoint L) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ Ring.inverse (compressedQuadraticDenominator L a) := by
  have hP := (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hL ha (σ := 1)).1
  have hs : star (Ring.inverse (signedDampedDenominator L a 1)) =
      Ring.inverse (signedDampedDenominator L a (-1)) := by
    rw [← Ring.inverse_star, ContinuousLinearMap.star_eq_adjoint,
      signedDampedDenominator_adjoint hL]
  rw [← signedDampedDenominator_plus_minus_factor, Ring.inverse_mul (Or.inl hP), ← hs]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)

theorem compressedPositiveResolvent_nonneg_le_one {L : K →L[ℂ] K}
    (hL : IsSelfAdjoint L) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ compressedPositiveResolvent L a ∧ compressedPositiveResolvent L a ≤ 1 := by
  constructor
  · rw [compressedPositiveResolvent_eq_adjoint_square hL ha]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self _)
  · rw [← sub_nonneg, compressedPositiveResolvent_eq_one_sub_inverse L a
      (compressedQuadraticDenominator_isUnit hL ha), sub_sub_cancel]
    exact compressedQuadraticDenominator_inverse_nonneg hL ha

theorem compressedPositiveResolvent_selfAdjoint_norm_le_one {L : K →L[ℂ] K}
    (hL : IsSelfAdjoint L) {a : ℝ} (ha : 0 ≤ a) :
    IsSelfAdjoint (compressedPositiveResolvent L a) ∧
      ‖compressedPositiveResolvent L a‖ ≤ 1 := by
  have hh := compressedPositiveResolvent_nonneg_le_one hL ha
  exact ⟨(ContinuousLinearMap.nonneg_iff_isPositive.mp hh.1).isSelfAdjoint,
    (CStarAlgebra.norm_le_one_iff_of_nonneg (compressedPositiveResolvent L a) hh.1).mpr hh.2⟩

end HighDimensionalNeumannPolya
