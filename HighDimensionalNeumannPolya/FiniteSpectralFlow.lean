module

public import HighDimensionalNeumannPolya.FiniteInvolutionCrossings
public import HighDimensionalNeumannPolya.FiniteSpectralCountContinuity
public import HighDimensionalNeumannPolya.FiniteLocalOscillation

/-!
The actual finite inertia change is bounded by the sum of nullities
at the actual singular times. For `J - t L`, those nullities are
bounded by the algebraic multiplicities of the actual `1/t`
eigenvalues of `J L`. Strict and inclusive final counts are covered.
-/

@[expose] public noncomputable section

open Set Module
open scoped Topology BigOperators

namespace HighDimensionalNeumannPolya

variable {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [FiniteDimensional ℂ K] [Fintype ι] [DecidableEq ι]

theorem finiteMatrixCountWithInclusion_eq_strict_of_isUnit
    (inclusive : Bool) (A : K →L[ℂ] K) (hA : IsSelfAdjoint A) (hAu : IsUnit A) :
    finiteMatrixNegativeCountWithInclusion inclusive A = finiteMatrixNegativeCount A := by
  rw [finiteMatrixNegativeCountWithInclusion_eq inclusive A hA,
    continuousLinearMap_ker_eq_bot_of_isUnit A hAu, finrank_bot]
  cases inclusive <;> simp

theorem finiteMatrixCountWithInclusion_path_difference_le_nullity_sum
    (inclusive : Bool) (A : ℝ → K →L[ℂ] K)
    (hA : Continuous A) (hreal : ∀ t, IsSelfAdjoint (A t))
    (S : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ t ∈ S, t ∈ Ioc a b)
    (hregular : ∀ t ∈ Icc a b, t ∉ S → IsUnit (A t)) :
    |(finiteMatrixNegativeCountWithInclusion inclusive (A b) : ℝ) -
        finiteMatrixNegativeCount (A a)| ≤
      ∑ t ∈ S, (Module.finrank ℂ (A t).ker : ℝ) := by
  have haS : a ∉ S := by
    intro ha
    exact (hS a ha).1.false
  have hau : IsUnit (A a) := hregular a ⟨le_rfl, hab⟩ haS
  have he := finite_local_oscillation_sum
    (fun t => (finiteMatrixNegativeCountWithInclusion inclusive (A t) : ℝ))
    (fun t => (Module.finrank ℂ (A t).ker : ℝ)) S hab hS
    (fun t _ => finiteMatrixCountWithInclusion_local_oscillation inclusive hA hreal t)
    (by
      intro t ht hnt
      rw [continuousLinearMap_ker_eq_bot_of_isUnit (A t) (hregular t ht hnt),
        finrank_bot, Nat.cast_zero])
  simpa only [finiteMatrixCountWithInclusion_eq_strict_of_isUnit inclusive
    (A a) (hreal a) hau] using he

def finiteAffineSingularTimes
    (b : Basis ι ℂ K) (J L : K →L[ℂ] K) (hJ : IsUnit J) : Finset ℝ :=
  (finiteAffine_singular_times_finite b J L hJ).toFinset.filter
    (fun t => t ∈ Ioc (0 : ℝ) 1)

omit [CompleteSpace K] in
theorem mem_finiteAffineSingularTimes
    (b : Basis ι ℂ K) (J L : K →L[ℂ] K) (hJ : IsUnit J) (t : ℝ) :
    t ∈ finiteAffineSingularTimes b J L hJ ↔
      ¬ IsUnit (J - (t : ℂ) • L) ∧ t ∈ Ioc (0 : ℝ) 1 := by
  classical
  simp only [finiteAffineSingularTimes, Finset.mem_filter, Set.Finite.mem_toFinset,
    mem_ofPred_eq]

theorem finiteAffine_inertia_difference_le_nullity_sum
    (inclusive : Bool) (b : Basis ι ℂ K) (J L : K →L[ℂ] K)
    (hJ : IsSelfAdjoint J) (hL : IsSelfAdjoint L) (hJu : IsUnit J) :
    |(finiteMatrixNegativeCountWithInclusion inclusive (J - L) : ℝ) -
        finiteMatrixNegativeCount J| ≤
      ∑ t ∈ finiteAffineSingularTimes b J L hJu,
        (Module.finrank ℂ (J - (t : ℂ) • L).ker : ℝ) := by
  classical
  let A : ℝ → K →L[ℂ] K := fun t => J - (t : ℂ) • L
  have hA : Continuous A := continuous_const.sub
    (Complex.continuous_ofReal.smul continuous_const)
  have hreal : ∀ t, IsSelfAdjoint (A t) := by
    intro t
    exact hJ.sub ((show IsSelfAdjoint (t : ℂ) by
      simp [isSelfAdjoint_iff]).smul hL)
  have he := finiteMatrixCountWithInclusion_path_difference_le_nullity_sum
    inclusive A hA hreal (finiteAffineSingularTimes b J L hJu) (a := 0) (b := 1)
    zero_le_one (fun t ht => ((mem_finiteAffineSingularTimes b J L hJu t).mp ht).2) (by
      intro t ht hnt
      by_cases ht0 : t = 0
      · simpa only [A, ht0, Complex.ofReal_zero, zero_smul, sub_zero] using hJu
      · by_contra hnu
        apply hnt
        apply (mem_finiteAffineSingularTimes b J L hJu t).mpr
        exact ⟨hnu, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩⟩)
  simpa only [A, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul,
    sub_zero] using he

theorem finiteInvolution_inertia_difference_le_algebraicMultiplicity_sum
    (inclusive : Bool) (b : Basis ι ℂ K) (J L : K →L[ℂ] K)
    (hJ : IsSelfAdjoint J) (hL : IsSelfAdjoint L) (hJ2 : J * J = 1) :
    |(finiteMatrixNegativeCountWithInclusion inclusive (J - L) : ℝ) -
        finiteMatrixNegativeCount J| ≤
      ∑ t ∈ finiteAffineSingularTimes b J L (⟨⟨J, J, hJ2, hJ2⟩, rfl⟩),
        ((J * L).toLinearMap.charpoly.rootMultiplicity (t⁻¹ : ℂ) : ℝ) := by
  classical
  have hJu : IsUnit J := ⟨⟨J, J, hJ2, hJ2⟩, rfl⟩
  apply (finiteAffine_inertia_difference_le_nullity_sum inclusive b J L hJ hL hJu).trans
  apply Finset.sum_le_sum
  intro t ht
  have ht0 := ((mem_finiteAffineSingularTimes b J L hJu t).mp ht).2.1.ne'
  exact_mod_cast involution_affine_nullity_le_algebraicMultiplicity J L hJ2 ht0

end HighDimensionalNeumannPolya
