module

public import HighDimensionalNeumannPolya.FiniteSpectralTruncation
public import HighDimensionalNeumannPolya.SchattenOne
public import HighDimensionalNeumannPolya.GramTrace

/-!
The capped singular trace is the sum of `min(1,s)` over the actual
eigenvalues of the operator modulus. The ordinary finite trace norm
is the sum of those singular values. The spectral truncation norm
therefore gives the manuscript's final capped trace inequality.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [FiniteDimensional ℂ K]

def finiteSingularValues (A : K →L[ℂ] K) : Fin (Module.finrank ℂ K) → ℝ :=
  finiteSelfAdjointEigenvalues (operatorModulus A) (operatorModulus_selfAdjoint A)

def finiteCappedSingularTrace (A : K →L[ℂ] K) : ℝ :=
  ∑ i, min 1 (finiteSingularValues A i)

theorem finiteSingularValues_nonneg (A : K →L[ℂ] K)
    (i : Fin (Module.finrank ℂ K)) : 0 ≤ finiteSingularValues A i := by
  let hM := operatorModulus_selfAdjoint A
  let b := hM.isSymmetric.eigenvectorBasis rfl
  have hv : operatorModulus A (b i) = (finiteSingularValues A i : ℂ) • b i :=
    hM.isSymmetric.apply_eigenvectorBasis rfl i
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (operatorModulus_nonneg A)).re_inner_nonneg_right (b i)
  change 0 ≤ (⟪b i, operatorModulus A (b i)⟫_ℂ).re at hp
  simpa only [hv, inner_smul_right, b.inner_eq_one, mul_one, Complex.ofReal_re] using hp

theorem finiteSingularValues_le_norm (A : K →L[ℂ] K)
    (i : Fin (Module.finrank ℂ K)) : finiteSingularValues A i ≤ ‖A‖ := by
  let hM := operatorModulus_selfAdjoint A
  let b := hM.isSymmetric.eigenvectorBasis rfl
  have hv : operatorModulus A (b i) = (finiteSingularValues A i : ℂ) • b i :=
    hM.isSymmetric.apply_eigenvectorBasis rfl i
  have hn := congrArg norm hv
  rw [operatorModulus_apply_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    b.norm_eq_one, mul_one, abs_of_nonneg (finiteSingularValues_nonneg A i)] at hn
  rw [← hn]
  simpa only [b.norm_eq_one, mul_one] using A.le_opNorm (b i)

theorem operatorTrace_modulus_eq_finiteSingularValues (A : K →L[ℂ] K) :
    operatorTrace (operatorModulus A) = ∑ i, (finiteSingularValues A i : ℂ) := by
  let hM := operatorModulus_selfAdjoint A
  let b := hM.isSymmetric.eigenvectorBasis rfl
  rw [operatorTrace_eq_finite_diagonal b]
  apply Finset.sum_congr rfl
  intro i _
  have hv : operatorModulus A (b i) = (finiteSingularValues A i : ℂ) • b i :=
    hM.isSymmetric.apply_eigenvectorBasis rfl i
  rw [hv, inner_smul_right, b.inner_eq_one, mul_one]

theorem finiteMatrixTraceOperator_norm_eq_singularValues (A : K →L[ℂ] K) :
    ‖finiteMatrixTraceOperator A‖ = ∑ i, finiteSingularValues A i := by
  have ht := nonnegative_operatorTrace_eq_positiveTrace
    (operatorModulus_nonneg A) ((positiveTrace_le_nuclearNorm (operatorModulus A)).trans_lt
      (isTraceClass_of_finiteDimensional_domain (operatorModulus A)).nuclearNorm_lt_top)
  have hr : (positiveTrace (operatorModulus A)).toReal =
      (operatorTrace (operatorModulus A)).re := by
    rw [ht, Complex.ofReal_re]
  change (nuclearNorm A).toReal = _
  rw [nuclearNorm_eq_schattenOneNorm]
  change (positiveTrace (operatorModulus A)).toReal = _
  rw [hr, operatorTrace_modulus_eq_finiteSingularValues, Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem finiteCappedSingularTrace_nonneg (A : K →L[ℂ] K) :
    0 ≤ finiteCappedSingularTrace A :=
  Finset.sum_nonneg fun i _ => le_min (by norm_num) (finiteSingularValues_nonneg A i)

theorem singularValue_le_bound_mul_cap {s M : ℝ}
    (hs : 0 ≤ s) (hM : 1 ≤ M) (hsM : s ≤ M) :
    s ≤ M * min 1 s := by
  by_cases hs1 : s ≤ 1
  · rw [min_eq_right hs1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hs
  · rw [min_eq_left (le_of_not_ge hs1), mul_one]
    exact hsM

theorem finiteMatrixTraceOperator_norm_le_capped
    (A : K →L[ℂ] K) {M : ℝ} (hM : 1 ≤ M) (hA : ‖A‖ ≤ M) :
    ‖finiteMatrixTraceOperator A‖ ≤ M * finiteCappedSingularTrace A := by
  rw [finiteMatrixTraceOperator_norm_eq_singularValues, finiteCappedSingularTrace,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => singularValue_le_bound_mul_cap
    (finiteSingularValues_nonneg A i) hM ((finiteSingularValues_le_norm A i).trans hA)

theorem finiteSpectralTruncation_interaction_norm_le
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (J : K →L[ℂ] K)
    (hJ : ‖J‖ ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    ‖finiteSpectralTruncation L hL T * J * finiteSpectralTruncation L hL T‖ ≤ T ^ 2 := by
  have hL0 := finiteSpectralTruncation_norm_le L hL hT
  calc
    _ ≤ (‖finiteSpectralTruncation L hL T‖ * ‖J‖) *
        ‖finiteSpectralTruncation L hL T‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (T * 1) * T := by gcongr
    _ = _ := by ring

theorem finiteSpectralTruncation_traceNorm_le_capped
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (J : K →L[ℂ] K)
    (hJ : ‖J‖ ≤ 1) {T : ℝ} (hT : 1 ≤ T) :
    ‖finiteMatrixTraceOperator
        (finiteSpectralTruncation L hL T * J * finiteSpectralTruncation L hL T)‖ ≤
      T ^ 2 * finiteCappedSingularTrace
        (finiteSpectralTruncation L hL T * J * finiteSpectralTruncation L hL T) := by
  apply finiteMatrixTraceOperator_norm_le_capped _
    (by nlinarith) (finiteSpectralTruncation_interaction_norm_le L hL J hJ (by linarith))

end HighDimensionalNeumannPolya
