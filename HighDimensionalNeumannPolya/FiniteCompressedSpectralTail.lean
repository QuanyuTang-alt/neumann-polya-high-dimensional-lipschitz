module

public import HighDimensionalNeumannPolya.CompressedResolventTraceBounds
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
The rational compression acts on the actual eigenvectors of a finite
self-adjoint operator. Counting its eigenvalues outside a strict absolute
threshold gives the manuscript's pointwise spectral tail trace bound.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def compressedResolventWeight (a ν : ℝ) : ℝ :=
  a ^ 2 * ν ^ 2 / (1 + a ^ 2 * ν ^ 2)

theorem compressedResolventWeight_nonneg (a ν : ℝ) :
    0 ≤ compressedResolventWeight a ν := by
  unfold compressedResolventWeight
  positivity

omit [CompleteSpace K] in
theorem ringInverse_apply_eigenvector {A : K →L[ℂ] K} (hA : IsUnit A)
    {v : K} {z : ℂ} (hz : z ≠ 0) (hv : A v = z • v) :
    Ring.inverse A v = z⁻¹ • v := by
  have hi : Ring.inverse A (A v) = v :=
    congrArg (fun T : K →L[ℂ] K => T v) (Ring.inverse_mul_cancel A hA)
  calc
    _ = Ring.inverse A (z⁻¹ • A v) := by
      rw [hv, smul_smul, inv_mul_cancel₀ hz, one_smul]
    _ = _ := by rw [map_smul, hi]

theorem compressedPositiveResolvent_apply_eigenvector {L : K →L[ℂ] K}
    (hL : IsSelfAdjoint L) {a : ℝ} (ha : 0 ≤ a) {v : K} {ν : ℝ}
    (hv : L v = (ν : ℂ) • v) :
    compressedPositiveResolvent L a v = (compressedResolventWeight a ν : ℂ) • v := by
  have hq : 0 < 1 + a ^ 2 * ν ^ 2 := by positivity
  have hqv : compressedQuadraticDenominator L a v =
      ((1 + a ^ 2 * ν ^ 2 : ℝ) : ℂ) • v := by
    simp only [compressedQuadraticDenominator, add_apply, one_apply_eq_self,
      smul_apply, mul_apply_eq_comp, hv, map_smul, smul_smul,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
      pow_two]
    module
  have hi := ringInverse_apply_eigenvector (compressedQuadraticDenominator_isUnit hL ha)
    (Complex.ofReal_ne_zero.mpr hq.ne') hqv
  simp only [compressedPositiveResolvent, smul_apply, mul_apply_eq_comp,
    hi, map_smul, hv, smul_smul]
  congr 1
  simp only [compressedResolventWeight, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one]
  ring

variable [FiniteDimensional ℂ K]

/-- The actual eigenvalues of `L`, counted with their spectral multiplicities. -/
def finiteSelfAdjointEigenvalues (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) :
    Fin (Module.finrank ℂ K) → ℝ :=
  hL.isSymmetric.eigenvalues rfl

/-- Strict absolute spectral count, including repeated eigenvalues. -/
def finiteAbsoluteSpectralCount (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (T : ℝ) : ℕ :=
  (Finset.univ.filter fun i => T < |finiteSelfAdjointEigenvalues L hL i|).card

theorem operatorTrace_compressedPositiveResolvent_eq_eigenvalue_sum
    {L : K →L[ℂ] K} (hL : IsSelfAdjoint L) {a : ℝ} (ha : 0 ≤ a) :
    operatorTrace (compressedPositiveResolvent L a) =
      ∑ i, (compressedResolventWeight a (finiteSelfAdjointEigenvalues L hL i) : ℂ) := by
  let b := hL.isSymmetric.eigenvectorBasis rfl
  rw [operatorTrace_eq_finite_diagonal b]
  apply Finset.sum_congr rfl
  intro i _
  have hv : L (b i) = (finiteSelfAdjointEigenvalues L hL i : ℂ) • b i :=
    hL.isSymmetric.apply_eigenvectorBasis rfl i
  rw [compressedPositiveResolvent_apply_eigenvector hL ha hv, inner_smul_right]
  rw [b.inner_eq_one, mul_one]

theorem compressedResolventWeight_inv_threshold {T ν : ℝ} (hT : 0 < T)
    (hν : T < |ν|) : 1 ≤ 2 * compressedResolventWeight T⁻¹ ν := by
  have hsq : T ^ 2 < ν ^ 2 := by
    have hh := mul_self_lt_mul_self hT.le hν
    simpa only [← sq, sq_abs] using hh
  have hTsq : 0 < T ^ 2 := sq_pos_of_pos hT
  have hinv : 1 ≤ T⁻¹ ^ 2 * ν ^ 2 := by
    rw [inv_pow, ← div_eq_inv_mul]
    exact (le_div_iff₀ hTsq).mpr (by simpa using hsq.le)
  unfold compressedResolventWeight
  have hd : 0 < 1 + T⁻¹ ^ 2 * ν ^ 2 := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hd]
  nlinarith

theorem finiteAbsoluteSpectralCount_le_twice_positiveTrace
    {L : K →L[ℂ] K} (hL : IsSelfAdjoint L) {T : ℝ} (hT : 0 < T) :
    (finiteAbsoluteSpectralCount L hL T : ℝ) ≤
      2 * (operatorTrace (compressedPositiveResolvent L T⁻¹)).re := by
  classical
  rw [operatorTrace_compressedPositiveResolvent_eq_eigenvalue_sum hL (inv_nonneg.mpr hT.le),
    Complex.re_sum]
  simp only [Complex.ofReal_re]
  unfold finiteAbsoluteSpectralCount
  have hc : ((Finset.univ.filter fun i => T < |finiteSelfAdjointEigenvalues L hL i|).card
      : ℝ) = ∑ _i ∈ Finset.univ.filter (fun i => T < |finiteSelfAdjointEigenvalues L hL i|),
        (1 : ℝ) := by simp
  rw [hc, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => T < |finiteSelfAdjointEigenvalues L hL i|),
        2 * compressedResolventWeight T⁻¹ (finiteSelfAdjointEigenvalues L hL i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact compressedResolventWeight_inv_threshold hT (Finset.mem_filter.mp hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => mul_nonneg (by norm_num) (compressedResolventWeight_nonneg _ _))

end HighDimensionalNeumannPolya
