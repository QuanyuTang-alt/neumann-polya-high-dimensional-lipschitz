module

public import HighDimensionalNeumannPolya.FinitePolarInteraction
public import HighDimensionalNeumannPolya.FiniteMatrixNuclearEmbedding
public import HighDimensionalNeumannPolya.OperatorNormTriangles

/-! Finite rank and Hilbert--Schmidt bounds for rectangular blocks. -/

@[expose] public noncomputable section
open Module
namespace HighDimensionalNeumannPolya

variable {H K V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def realRank (A : H →L[ℂ] K) : ℝ := (finrank ℂ A.range : ℝ)

theorem realRank_nonneg (A : H →L[ℂ] K) : 0 ≤ realRank A := Nat.cast_nonneg _

@[simp] theorem realRank_zero : realRank (0 : H →L[ℂ] K) = 0 := by
  have hr : (0 : H →L[ℂ] K).range = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x, rfl⟩
    exact Submodule.zero_mem _
  rw [realRank, hr, finrank_bot, Nat.cast_zero]

theorem realRank_add_le [FiniteDimensional ℂ K] (A B : H →L[ℂ] K) :
    realRank (A+B) ≤ realRank A + realRank B := by
  have hs : (A+B).range ≤ A.range ⊔ B.range := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨A x, ⟨x,rfl⟩, B x, ⟨x,rfl⟩,rfl⟩
  unfold realRank
  exact_mod_cast (Submodule.finrank_mono hs).trans
    (Submodule.finrank_add_le_finrank_add_finrank A.range B.range)

theorem realRank_comp_le_left [FiniteDimensional ℂ V] (A : K →L[ℂ] V) (B : H →L[ℂ] K) :
    realRank (A.comp B) ≤ realRank A := by
  unfold realRank
  exact Nat.cast_le.mpr (Submodule.finrank_mono (by rintro _ ⟨x,rfl⟩; exact ⟨B x,rfl⟩))

theorem realRank_comp_le_right [FiniteDimensional ℂ K] (A : K →L[ℂ] V) (B : H →L[ℂ] K) :
    realRank (A.comp B) ≤ realRank B := by
  apply Nat.cast_le.mpr
  change finrank ℂ (LinearMap.range (A.toLinearMap.comp B.toLinearMap)) ≤ _
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

variable [CompleteSpace H] [CompleteSpace K] [CompleteSpace V]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
theorem finiteHS_sq_sum {ι : Type*} [Fintype ι] (A : H →L[ℂ] K)
    (b : OrthonormalBasis ι ℂ H) :
    hilbertSchmidtNorm A ^ 2 = ∑ i, ‖A (b i)‖ ^ 2 := by
  rw [hilbertSchmidtNorm_sq, finiteHilbertSchmidtSq_eq_basis_sum A b,
    ENNReal.toReal_sum (by intros; exact ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

omit [FiniteDimensional ℂ V] in
theorem traceNorm_comp_hilbert (A : K →L[ℂ] V) (B : H →L[ℂ] K) :
    traceNorm (A.comp B) ≤ hilbertSchmidtNorm A * hilbertSchmidtNorm B := by
  let W := (polarFactor (A.comp B)).adjoint
  have hw : ‖W‖ ≤ 1 := by
    rw [show W = _ from rfl, ContinuousLinearMap.adjoint.norm_map]
    exact polarFactor_norm_le _
  have he : traceNorm (A.comp B) = traceNorm ((W.comp A).comp B) := by
    rw [ContinuousLinearMap.comp_assoc, show W = _ from rfl,
      polarFactor_adjoint_comp, traceNorm, traceNorm, nuclearNorm_modulus]
  rw [he]
  have ha := isHilbertSchmidt_of_finiteDimensional_domain A
  have hb := isHilbertSchmidt_of_finiteDimensional_domain B
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hilbertSchmidt_adjoint_comp_nuclearNorm_le (ha.comp_left W).adjoint hb)
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    ContinuousLinearMap.adjoint_adjoint, hilbertSchmidtSq_adjoint] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (hilbertSchmidtNorm_nonneg B))
  exact (hilbertSchmidtNorm_comp_left_le ha W).trans
    (mul_le_of_le_one_left (hilbertSchmidtNorm_nonneg _) hw)

end HighDimensionalNeumannPolya
