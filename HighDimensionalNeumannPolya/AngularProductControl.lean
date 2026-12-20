module

public import HighDimensionalNeumannPolya.OriginalSignedEndpointModels

/-!
Multiplying an angular weight by a real matrix entry preserves its
unit bound and costs the sum of the two derivative budgets. The scalar
source budget is monotone in that derivative budget.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ} {b v : Point d → ℝ} {M M' : ℝ}

theorem angularProduct_abs_le_one (hb : ∀ y, |b y| ≤ 1)
    (hv : ∀ y, |v y| ≤ 1) (y : Point d) :
    |b y * v y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul (hb y) (hv y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem angularProduct_fderiv_le (hb : ContDiff ℝ 1 b) (hv : ContDiff ℝ 1 v)
    (hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M) (hdv : ∀ y, ‖fderiv ℝ v y‖ ≤ M')
    (hvb : ∀ y, |b y| ≤ 1) (hvv : ∀ y, |v y| ≤ 1) (y : Point d) :
    ‖fderiv ℝ (fun y => b y * v y) y‖ ≤ M + M' := by
  rw [fderiv_fun_mul ((hb.differentiable (by norm_num)) y)
    ((hv.differentiable (by norm_num)) y)]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ 1 * ‖fderiv ℝ v y‖ + 1 * ‖fderiv ℝ b y‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (hvb y) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hvv y) (norm_nonneg _))
    _ ≤ M' + M := by simpa only [one_mul] using add_le_add (hdv y) (hdb y)
    _ = _ := add_comm _ _

theorem angularBoundedSymbol_product_operator
    (hb : ContDiff ℝ 1 b) (hv : ContDiff ℝ 1 v)
    (hvb : ∀ y, |b y| ≤ 1) (hvv : ∀ y, |v y| ≤ 1) :
    (angularBoundedSymbol (fun y => b y * v y) (hb.mul hv)
      (angularProduct_abs_le_one hvb hvv)).operator volume =
      (angularBoundedSymbol b hb hvb).operator volume *
        (angularBoundedSymbol v hv hvv).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  exact Complex.ofReal_mul _ _

theorem signedScalarRelativeControlConstant_mono
    {ε : ℝ≥0} {a η C c Λ₀ : ℝ} (ha : 0 < a)
    (hM : 0 ≤ M) (hMM' : M ≤ M') (hη : 0 < η) (hC : 0 ≤ C)
    (hΛ₀ : 0 < Λ₀) :
    signedScalarRelativeControlConstant ε a ha M η C c Λ₀ ≤
      signedScalarRelativeControlConstant ε a ha M' η C c Λ₀ := by
  have hJ := signedInverseRootControlConstant_nonneg hη hC
  have hN := sourceSignedNumeratorConstant_nonneg ε ha
  unfold signedScalarRelativeControlConstant sourceSignedNuConstant
  dsimp only
  gcongr

end HighDimensionalNeumannPolya
