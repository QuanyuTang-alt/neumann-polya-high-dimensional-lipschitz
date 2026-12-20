module

public import HighDimensionalNeumannPolya.FiniteFrequencyColumns

/-! Real diagonal calculus for a common finite momentum basis. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (b : OrthonormalBasis ι ℂ H)

theorem basis_ext {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {A B : H →L[ℂ] G} (h : ∀ i, A (b i) = B (b i)) : A = B := by
  ext x
  rw [← b.sum_repr x]
  simp only [map_sum,map_smul,h]

def basisDiag (a : ι → ℝ) := finiteBasisDiagonal b (fun i => (a i : ℂ))

@[simp] theorem basisDiag_apply (a : ι → ℝ) (i : ι) :
    basisDiag b a (b i) = (a i : ℂ) • b i := finiteBasisDiagonal_apply_basis _ _ _

theorem basisDiag_add (a c : ι → ℝ) : basisDiag b a + basisDiag b c =
    basisDiag b (fun i => a i + c i) := by
  apply basis_ext b
  intro i
  simp only [add_apply,basisDiag_apply,Complex.ofReal_add,add_smul]

theorem basisDiag_sub (a c : ι → ℝ) : basisDiag b a - basisDiag b c =
    basisDiag b (fun i => a i - c i) := by
  apply basis_ext b
  intro i
  simp only [sub_apply,basisDiag_apply,Complex.ofReal_sub,sub_smul]

theorem basisDiag_mul (a c : ι → ℝ) : basisDiag b a * basisDiag b c =
    basisDiag b (fun i => a i * c i) := by
  apply basis_ext b
  intro i
  simp only [mul_apply_eq_comp,basisDiag_apply,map_smul,smul_smul,Complex.ofReal_mul]
  rw [mul_comm]

@[simp] theorem basisDiag_one : basisDiag b (fun _ => 1) = 1 := by
  apply basis_ext b
  intro i
  simp

@[simp] theorem basisDiag_zero : basisDiag b (fun _ => 0) = 0 := by
  apply basis_ext b
  intro i
  simp

theorem basisDiag_unit {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) : IsUnit (basisDiag b a) := by
  refine ⟨⟨basisDiag b a,basisDiag b (fun i => (a i)⁻¹),?_,?_⟩,rfl⟩ <;>
    simp only [basisDiag_mul,mul_inv_cancel₀ (ha _),inv_mul_cancel₀ (ha _),basisDiag_one]

variable [CompleteSpace H]

theorem basisDiag_self (a : ι → ℝ) : IsSelfAdjoint (basisDiag b a) :=
  finiteBasisDiagonal_selfAdjoint b a

theorem basisDiag_inner (a : ι → ℝ) (i : ι) (v : H) :
    ⟪b i, basisDiag b a v⟫_ℂ = (a i : ℂ) * ⟪b i, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left,(basisDiag_self b a).adjoint_eq,
    basisDiag_apply, inner_smul_left,Complex.conj_ofReal]

theorem basisDiag_norm {a : ι → ℝ} {T : ℝ} (hT : 0 ≤ T) (h : ∀ i, |a i| ≤ T) :
    ‖basisDiag b a‖ ≤ T := by
  apply (basisDiag b a).opNorm_le_bound hT
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hT (norm_nonneg x))).mp
  rw [mul_pow,← b.sum_sq_norm_inner_right,← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [basisDiag_inner,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (sq_nonneg _)

theorem basisDiag_annihilate {W : H →L[ℂ] H} (hw : IsSelfAdjoint W) {a : ι → ℝ}
    (h : ∀ i, a i ≠ 0 → W (b i) = 0) : W * basisDiag b a = 0 ∧ basisDiag b a * W = 0 := by
  have he : W * basisDiag b a = 0 := by
    apply basis_ext b
    intro i
    by_cases hi : a i = 0
    · simp [hi]
    · simp [h i hi]
  refine ⟨he,?_⟩
  have he' := congrArg (fun A : H →L[ℂ] H => star A) he
  simpa only [star_mul, (basisDiag_self b a).star_eq, hw.star_eq, star_zero] using he'

end HighDimensionalNeumannPolya
