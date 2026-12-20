module

public import HighDimensionalNeumannPolya.SourceScalarFactors

/-!
Four evaluations reconstruct every source expression of degrees two
through five. The coefficients have an explicit fifth-power majorant
for real scale at least one.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

def sourceScaleCoefficient (z : ℂ) : Fin 4 → ℂ :=
  ![-z ^ 2 * (z - 2) * (z - 3) * (z - 4) / 6,
    z ^ 2 * (z - 1) * (z - 3) * (z - 4) / 8,
    -z ^ 2 * (z - 1) * (z - 2) * (z - 4) / 18,
    z ^ 2 * (z - 1) * (z - 2) * (z - 3) / 96]

def sourceDegreeFiveModel {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A B C D : M) (z : ℂ) : M :=
  z ^ 2 • A + z ^ 3 • B + z ^ 4 • C + z ^ 5 • D

theorem sourceDegreeFiveModel_reconstruction
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A B C D : M) (z : ℂ) :
    sourceDegreeFiveModel A B C D z =
      ∑ i : Fin 4, sourceScaleCoefficient z i •
        sourceDegreeFiveModel A B C D ((i.val + 1 : ℕ) : ℂ) := by
  simp only [Fin.sum_univ_four, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_add,
    Nat.cast_one, Nat.cast_zero, sourceScaleCoefficient, Matrix.cons_val,
    sourceDegreeFiveModel]
  module

def sourceWeightedScaleModel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U V F G : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  (1 + z • F) * (z ^ 2 • U + z ^ 3 • V) * (1 + z • G)

theorem sourceWeightedScaleModel_eq_degreeFive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U V F G : H →L[ℂ] H) (z : ℂ) :
    sourceWeightedScaleModel U V F G z =
      sourceDegreeFiveModel U (V + F * U + U * G)
        (F * V + V * G + F * U * G) (F * V * G) z := by
  simp only [sourceWeightedScaleModel, sourceDegreeFiveModel, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, smul_add]
  module

theorem sourceWeightedScaleModel_reconstruction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U V F G : H →L[ℂ] H) (z : ℂ) :
    sourceWeightedScaleModel U V F G z =
      ∑ i : Fin 4, sourceScaleCoefficient z i •
        sourceWeightedScaleModel U V F G ((i.val + 1 : ℕ) : ℂ) := by
  simp only [sourceWeightedScaleModel_eq_degreeFive]
  exact sourceDegreeFiveModel_reconstruction _ _ _ _ z

theorem sourceScaleCoefficient_norm_le {C : ℝ} (hC : 1 ≤ C) (i : Fin 4) :
    ‖sourceScaleCoefficient (C : ℂ) i‖ ≤ 64 * C ^ 5 := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hdiff (k : ℝ) (hk : 1 ≤ k) (hk4 : k ≤ 4) :
      ‖(C : ℂ) - (k : ℂ)‖ ≤ 4 * C := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [hC, hk, hk4]
  have hpow : ‖(C : ℂ) ^ 2‖ = C ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0]
  have hprod (k l m : ℝ) (hk : 1 ≤ k) (hk4 : k ≤ 4)
      (hl : 1 ≤ l) (hl4 : l ≤ 4) (hm : 1 ≤ m) (hm4 : m ≤ 4) :
      ‖(C : ℂ) ^ 2 * ((C : ℂ) - k) * ((C : ℂ) - l) * ((C : ℂ) - m)‖ ≤
        64 * C ^ 5 := by
    simp only [norm_mul, hpow]
    exact (mul_le_mul
      (mul_le_mul
        (mul_le_mul_of_nonneg_left (hdiff k hk hk4) (sq_nonneg C))
        (hdiff l hl hl4) (norm_nonneg _) (by positivity))
      (hdiff m hm hm4) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hden (z : ℂ) (n : ℝ) (hn : 1 ≤ n) :
      ‖z / (n : ℂ)‖ ≤ ‖z‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hn)]
    exact div_le_self (norm_nonneg z) hn
  fin_cases i <;> simp only [sourceScaleCoefficient]
  · rw [show -(C : ℂ) ^ 2 * ((C : ℂ) - 2) * ((C : ℂ) - 3) * ((C : ℂ) - 4) =
      -((C : ℂ) ^ 2 * ((C : ℂ) - 2) * ((C : ℂ) - 3) * ((C : ℂ) - 4)) by ring]
    exact (hden _ 6 (by norm_num)).trans (by
      rw [norm_neg]
      exact hprod 2 3 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
  · exact (hden _ 8 (by norm_num)).trans
      (hprod 1 3 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
  · rw [show -(C : ℂ) ^ 2 * ((C : ℂ) - 1) * ((C : ℂ) - 2) * ((C : ℂ) - 4) =
      -((C : ℂ) ^ 2 * ((C : ℂ) - 1) * ((C : ℂ) - 2) * ((C : ℂ) - 4)) by ring]
    exact (hden _ 18 (by norm_num)).trans (by
      rw [norm_neg]
      exact hprod 1 2 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
  · exact (hden _ 96 (by norm_num)).trans
      (hprod 1 2 3 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))

end HighDimensionalNeumannPolya
