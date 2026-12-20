module

public import HighDimensionalNeumannPolya.FiniteProjectedSchurBounds
public import HighDimensionalNeumannPolya.FiniteTraceLogDeterminant

/-!
The actual affine determinant is a nonzero polynomial. Its singular
times are finite. At a positive time the actual kernel is the
eigenspace of `J L` with eigenvalue `1/t`, and its dimension is bounded
by the algebraic multiplicity. On `(0,1]` that eigenvalue is real and
at least one. This does not yet telescope the inertia changes.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Module

namespace HighDimensionalNeumannPolya

variable {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [FiniteDimensional ℂ K] [Fintype ι] [DecidableEq ι]

def finiteAffineDeterminantPolynomial (b : Basis ι ℂ K) (J L : K →L[ℂ] K) :
    Polynomial ℂ :=
  Matrix.det (fun i j => Polynomial.C (finiteBasisMatrix b J i j) -
    Polynomial.X * Polynomial.C (finiteBasisMatrix b L i j))

omit [CompleteSpace K] [FiniteDimensional ℂ K] in
theorem finiteAffineDeterminantPolynomial_eval
    (b : Basis ι ℂ K) (J L : K →L[ℂ] K) (z : ℂ) :
    (finiteAffineDeterminantPolynomial b J L).eval z =
      (finiteBasisMatrix b (J - z • L)).det := by
  let M : Matrix ι ι (Polynomial ℂ) := fun i j =>
    Polynomial.C (finiteBasisMatrix b J i j) -
      Polynomial.X * Polynomial.C (finiteBasisMatrix b L i j)
  have he := (Polynomial.evalRingHom z).map_det M
  have hm : M.map (Polynomial.evalRingHom z) = finiteBasisMatrix b (J - z • L) := by
    ext i j
    change (Polynomial.C (finiteBasisMatrix b J i j) -
      Polynomial.X * Polynomial.C (finiteBasisMatrix b L i j)).eval z =
        finiteBasisMatrix b (J - z • L) i j
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, finiteBasisMatrix_apply, sub_apply, smul_apply, map_sub, map_smul,
      Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  exact he.trans (congrArg Matrix.det hm)

omit [CompleteSpace K] in
theorem finiteAffineDeterminantPolynomial_ne_zero
    (b : Basis ι ℂ K) (J L : K →L[ℂ] K) (hJ : IsUnit J) :
    finiteAffineDeterminantPolynomial b J L ≠ 0 := by
  intro he
  have hv := finiteAffineDeterminantPolynomial_eval b J L 0
  rw [he, Polynomial.eval_zero, zero_smul, sub_zero] at hv
  exact (finiteBasisMatrix_det_ne_zero_iff b J).mpr hJ hv.symm

omit [CompleteSpace K] in
theorem finiteAffine_singular_times_finite
    (b : Basis ι ℂ K) (J L : K →L[ℂ] K) (hJ : IsUnit J) :
    Set.Finite {t : ℝ | ¬ IsUnit (J - (t : ℂ) • L)} := by
  have hp := Polynomial.finite_setOfPred_isRoot
    (finiteAffineDeterminantPolynomial_ne_zero b J L hJ)
  have hpre := hp.preimage Complex.ofReal_injective.injOn
  apply hpre.subset
  intro t ht
  change (finiteAffineDeterminantPolynomial b J L).IsRoot (t : ℂ)
  rw [Polynomial.IsRoot, finiteAffineDeterminantPolynomial_eval]
  exact not_ne_iff.mp (fun hn => ht ((finiteBasisMatrix_det_ne_zero_iff b _).mp hn))

omit [CompleteSpace K] [FiniteDimensional ℂ K] in
theorem involution_affine_kernel_eq_eigenspace
    (J L : K →L[ℂ] K) (hJ2 : J * J = 1) {t : ℝ} (ht : t ≠ 0) :
    (J - (t : ℂ) • L).ker =
      Module.End.eigenspace (J * L).toLinearMap (t⁻¹ : ℂ) := by
  ext v
  change J v - (t : ℂ) • L v = 0 ↔
    v ∈ Module.End.eigenspace (J * L).toLinearMap (t⁻¹ : ℂ)
  rw [Module.End.mem_eigenspace_iff]
  have hJv : J (J v) = v := by
    have he := congrArg (fun A : K →L[ℂ] K => A v) hJ2
    exact he
  have htn : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  constructor
  · intro hv
    have he := congrArg J (sub_eq_zero.mp hv)
    rw [hJv, map_smul] at he
    have hh := congrArg (fun w : K => (t⁻¹ : ℂ) • w) he
    rw [smul_smul, inv_mul_cancel₀ htn, one_smul] at hh
    exact hh.symm
  · intro hv
    change J (L v) = (t⁻¹ : ℂ) • v at hv
    have he := congrArg J hv
    rw [map_smul] at he
    have hJL : J (J (L v)) = L v :=
      congrArg (fun A : K →L[ℂ] K => A (L v)) hJ2
    rw [hJL] at he
    have hh := congrArg (fun w : K => (t : ℂ) • w) he
    rw [smul_smul, mul_inv_cancel₀ htn, one_smul] at hh
    exact sub_eq_zero.mpr hh.symm

omit [CompleteSpace K] in
theorem involution_affine_nullity_le_algebraicMultiplicity
    (J L : K →L[ℂ] K) (hJ2 : J * J = 1) {t : ℝ} (ht : t ≠ 0) :
    Module.finrank ℂ (J - (t : ℂ) • L).ker ≤
      (J * L).toLinearMap.charpoly.rootMultiplicity (t⁻¹ : ℂ) := by
  rw [involution_affine_kernel_eq_eigenspace J L hJ2 ht]
  exact LinearMap.finrank_eigenspace_le _ _

theorem involution_affine_singular_hasEigenvalue
    (J L : K →L[ℂ] K) (hJ2 : J * J = 1) {t : ℝ} (ht : t ≠ 0)
    (hs : ¬ IsUnit (J - (t : ℂ) • L)) :
    Module.End.HasEigenvalue (J * L).toLinearMap (t⁻¹ : ℂ) := by
  rw [Module.End.hasEigenvalue_iff,
    ← involution_affine_kernel_eq_eigenspace J L hJ2 ht]
  intro hk
  apply hs
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hi : Function.Injective (J - (t : ℂ) • L).toLinearMap := LinearMap.ker_eq_bot.mp hk
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem involution_affine_singular_eigenvalue_ge_one
    (J L : K →L[ℂ] K) (hJ2 : J * J = 1) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hs : ¬ IsUnit (J - (t : ℂ) • L)) :
    Module.End.HasEigenvalue (J * L).toLinearMap (t⁻¹ : ℂ) ∧ 1 ≤ t⁻¹ := by
  exact ⟨involution_affine_singular_hasEigenvalue J L hJ2 ht.1.ne' hs,
    (one_le_inv₀ ht.1).mpr ht.2⟩

end HighDimensionalNeumannPolya
