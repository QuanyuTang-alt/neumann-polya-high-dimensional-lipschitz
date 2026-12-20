module

public import HighDimensionalNeumannPolya.TraceEigenbasis
public import HighDimensionalNeumannPolya.HilbertSchmidtBasis

/-!
Scalar expansions in an orthonormal basis, for the variational
inequality and the sign of a double commutator.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem symmetric_inner_eq {A : H →L[ℂ] H} (hA : A.toLinearMap.IsSymmetric) (x y : H) :
    ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := hA _ _

theorem realDiagonal_add (A B : H →L[ℂ] H) (u : H) :
    realDiagonal (A + B) u = realDiagonal A u + realDiagonal B u := by
  rw [realDiagonal, add_apply, inner_add_right, Complex.add_re]
  rfl

theorem realDiagonal_sub (A B : H →L[ℂ] H) (u : H) :
    realDiagonal (A - B) u = realDiagonal A u - realDiagonal B u := by
  rw [realDiagonal, sub_apply, inner_sub_right, Complex.sub_re]
  rfl

theorem realDiagonal_mul_of_eigen_right {A : H →L[ℂ] H} {u : H} {a : ℝ}
    (hu : A u = (a : ℂ) • u) (B : H →L[ℂ] H) :
    realDiagonal (B * A) u = a * realDiagonal B u := by
  change (⟪u, B (A u)⟫_ℂ).re = _
  rw [hu, map_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem realDiagonal_mul_of_eigen_left {A : H →L[ℂ] H} (hA : A.toLinearMap.IsSymmetric)
    {u : H} {a : ℝ} (hu : A u = (a : ℂ) • u) (B : H →L[ℂ] H) :
    realDiagonal (A * B) u = a * realDiagonal B u := by
  change (⟪u, A (B u)⟫_ℂ).re = _
  rw [← symmetric_inner_eq hA u (B u), hu, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem realDiagonal_square (A : H →L[ℂ] H) (hA : A.toLinearMap.IsSymmetric) (u : H) :
    realDiagonal (A * A) u = ‖A u‖ ^ 2 := by
  change (⟪u, A (A u)⟫_ℂ).re = _
  rw [← symmetric_inner_eq hA u (A u)]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem realDiagonal_sandwich (A : H →L[ℂ] H) (hA : A.toLinearMap.IsSymmetric)
    (B : H →L[ℂ] H) (u : H) :
    realDiagonal (A * B * A) u = realDiagonal B (A u) := by
  change (⟪u, A (B (A u))⟫_ℂ).re = _
  rw [← symmetric_inner_eq hA u (B (A u))]
  rfl

theorem hasSum_realDiagonal_eigen {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (hA : A.toLinearMap.IsSymmetric) (a : ι → ℝ) (he : ∀ i, A (b i) = (a i : ℂ) • b i)
    (x : H) :
    HasSum (fun i => a i * ‖⟪b i, x⟫_ℂ‖ ^ 2) (realDiagonal A x) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner x (A x))
  refine h.congr_fun fun i => ?_
  have hs : ⟪b i, A x⟫_ℂ = ⟪A (b i), x⟫_ℂ := (hA _ _).symm
  rw [hs, he, inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm x (b i),
    mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

end HighDimensionalNeumannPolya
