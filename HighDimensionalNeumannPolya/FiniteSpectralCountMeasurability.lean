module

public import HighDimensionalNeumannPolya.FiniteSpectralCountBasis
public import HighDimensionalNeumannPolya.FiniteCompressedMeasurability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
Finite operator rank is Borel measurable because each rank lower bound
is open. The actual finite positive spectral dimension is the rank of
the continuous positive part on self-adjoint families. Consequently the
actual negative count and absolute spectral tail are measurable, and
every integrable density gives an integrable weighted tail count.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [FiniteDimensional ℂ K]

omit [CompleteSpace K] in
theorem measurable_finiteOperatorRank :
    Measurable (fun A : K →L[ℂ] K => Module.finrank ℂ A.range) := by
  apply measurable_of_Ici
  intro n
  have ho := isOpen_setOfPred_nat_le_rank (𝕜 := ℂ) (E := K) (F := K) n
  have he : {A : K →L[ℂ] K | (n : Cardinal) ≤ A.toLinearMap.rank} =
      (fun A : K →L[ℂ] K => Module.finrank ℂ A.range) ⁻¹' Ici n := by
    ext A
    simp only [mem_ofPred_eq, mem_preimage, mem_Ici, LinearMap.rank,
      ← Module.finrank_eq_rank, Nat.cast_le]
  exact he ▸ ho.measurableSet

theorem positiveSpectralSubspace_finrank_eq_rank_posPart (A : K →L[ℂ] K) :
    Module.finrank ℂ (positiveSpectralSubspace A) = Module.finrank ℂ A⁺.range := by
  rw [positiveSpectralSubspace, Submodule.topologicalClosure_eq_self]

variable {P : Type*} [MeasurableSpace P]

theorem measurable_posPart_selfAdjoint_family
    {A : P → K →L[ℂ] K} (hA : Measurable A) (hreal : ∀ p, IsSelfAdjoint (A p)) :
    Measurable (fun p => (A p)⁺) := by
  have hm : Measurable (fun p => (2⁻¹ : ℝ) • (CFC.abs (A p) + A p)) :=
    ((CFC.continuous_abs.measurable.comp hA).add hA).const_smul (2⁻¹ : ℝ)
  convert hm using 1
  funext p
  rw [CFC.abs_add_self (A p) (hreal p), two_smul, smul_add, ← add_smul]
  norm_num

theorem measurable_finitePositiveSpectralDimension
    {A : P → K →L[ℂ] K} (hA : Measurable A) (hreal : ∀ p, IsSelfAdjoint (A p)) :
    Measurable (fun p => Module.finrank ℂ (positiveSpectralSubspace (A p))) := by
  simp_rw [positiveSpectralSubspace_finrank_eq_rank_posPart]
  exact measurable_finiteOperatorRank.comp (measurable_posPart_selfAdjoint_family hA hreal)

theorem measurable_finiteMatrixNegativeCount
    {A : P → K →L[ℂ] K} (hA : Measurable A) (hreal : ∀ p, IsSelfAdjoint (A p)) :
    Measurable (fun p => finiteMatrixNegativeCount (A p)) :=
  measurable_finitePositiveSpectralDimension hA.neg (fun p => (hreal p).neg)

theorem measurable_finiteAbsoluteSpectralCount
    {L : P → K →L[ℂ] K} (hL : Measurable L) (hreal : ∀ p, IsSelfAdjoint (L p))
    {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun p => finiteAbsoluteSpectralCount (L p) (hreal p) T) := by
  simp_rw [finiteAbsoluteSpectralCount_eq_negativeCount_square _ _ hT]
  apply measurable_finiteMatrixNegativeCount (measurable_const.sub (hL.mul hL))
  intro p
  change IsSelfAdjoint ((T ^ 2 : ℂ) • (1 : K →L[ℂ] K) - L p * L p)
  exact ((show IsSelfAdjoint (T ^ 2 : ℂ) by simp [isSelfAdjoint_iff]).smul
    (IsSelfAdjoint.one _)).sub (by simpa only [pow_two] using (hreal p).pow 2)

theorem finiteAbsoluteSpectralCount_le_finrank
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (T : ℝ) :
    finiteAbsoluteSpectralCount L hL T ≤ Module.finrank ℂ K := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem integrable_density_finiteAbsoluteSpectralCount
    (μ : Measure P) {L : P → K →L[ℂ] K}
    (hL : Measurable L) (hreal : ∀ p, IsSelfAdjoint (L p))
    {ρ : P → ℝ} (hρ : Integrable ρ μ) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun p => ρ p * (finiteAbsoluteSpectralCount (L p) (hreal p) T : ℝ)) μ := by
  have hm := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (measurable_finiteAbsoluteSpectralCount hL hreal hT)
  apply (hρ.norm.mul_const (Module.finrank ℂ K : ℝ)).mono'
    (hρ.aestronglyMeasurable.mul hm.stronglyMeasurable.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun p => by
    have hd : (finiteAbsoluteSpectralCount (L p) (hreal p) T : ℝ) ≤
        (Module.finrank ℂ K : ℝ) := by
      exact_mod_cast finiteAbsoluteSpectralCount_le_finrank (L p) (hreal p) T
    change ‖ρ p * (finiteAbsoluteSpectralCount (L p) (hreal p) T : ℝ)‖ ≤
      ‖ρ p‖ * (Module.finrank ℂ K : ℝ)
    simpa only [norm_mul, Real.norm_eq_abs, Nat.abs_cast] using
      mul_le_mul_of_nonneg_left hd (abs_nonneg (ρ p))

end HighDimensionalNeumannPolya
