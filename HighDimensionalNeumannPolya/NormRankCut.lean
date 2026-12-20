module

public import HighDimensionalNeumannPolya.ProductTruncation
public import HighDimensionalNeumannPolya.FiniteSpectralCountBasis

/-! A rank budget for approximation in operator norm. This permits
composition and summation of row estimates without a measurable
choice of singular vectors. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {H K V : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def NormRankCut (A : H →L[ℂ] K) (T u : ℝ) : Prop :=
  ∃ B : H →L[ℂ] K, ‖B‖ ≤ T ∧ realRank (A-B) ≤ u

variable {A B : H →L[ℂ] K} {T U a b : ℝ}

theorem NormRankCut.exact (A : H →L[ℂ] K) (h : ‖A‖ ≤ T) : NormRankCut A T 0 :=
  ⟨A,h,by simp⟩

theorem NormRankCut.mono (h : NormRankCut A T a) (ht : T ≤ U) (ha : a ≤ b) :
    NormRankCut A U b := by
  obtain ⟨Y,hy,he⟩ := h
  exact ⟨Y,hy.trans ht,he.trans ha⟩

theorem NormRankCut.add [FiniteDimensional ℂ K] (h : NormRankCut A T a)
    (k : NormRankCut B U b) : NormRankCut (A+B) (T+U) (a+b) := by
  obtain ⟨Y,hy,he⟩ := h
  obtain ⟨Z,hz,hf⟩ := k
  refine ⟨Y+Z,(norm_add_le _ _).trans (add_le_add hy hz), ?_⟩
  rw [show A+B-(Y+Z) = (A-Y)+(B-Z) by abel]
  exact (realRank_add_le _ _).trans (add_le_add he hf)

theorem NormRankCut.comp [FiniteDimensional ℂ K] [FiniteDimensional ℂ V]
    {D : K →L[ℂ] V} (h : NormRankCut D T a) (k : NormRankCut A U b) :
    NormRankCut (D.comp A) (T*U) (a+b) := by
  obtain ⟨Y,hy,he⟩ := h
  obtain ⟨Z,hz,hf⟩ := k
  refine ⟨Y.comp Z, (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hy hz (norm_nonneg _) ((norm_nonneg _).trans hy)), ?_⟩
  rw [show D.comp A - Y.comp Z = (D-Y).comp A + Y.comp (A-Z) by
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]; abel]
  exact (realRank_add_le _ _).trans (add_le_add
    ((realRank_comp_le_left _ _).trans he) ((realRank_comp_le_right _ _).trans hf))

variable [CompleteSpace K] [FiniteDimensional ℂ K]
  {L : K →L[ℂ] K}

theorem normRankCut_spectral (hL : IsSelfAdjoint L) (hT : 0 ≤ T) :
    NormRankCut L T (finiteAbsoluteSpectralCount L hL T) :=
  ⟨_,finiteSpectralTruncation_norm_le L hL hT,
    Nat.cast_le.mpr (finiteSpectralTruncation_error_rank_le L hL T)⟩

theorem NormRankCut.count (h : NormRankCut L T a) (hL : IsSelfAdjoint L)
    (hT : 0 ≤ T) : (finiteAbsoluteSpectralCount L hL T : ℝ) ≤ a := by
  obtain ⟨Y,hy,he⟩ := h
  rw [finiteAbsoluteSpectralCount_eq_negativeCount_square L hL hT]
  let M := (T ^ 2 : ℂ) • (1 : K →L[ℂ] K) - L * L
  have hm : IsSelfAdjoint M := ((show IsSelfAdjoint (T ^ 2 : ℂ) by
    simp [isSelfAdjoint_iff]).smul (IsSelfAdjoint.one _)).sub (by simpa only [pow_two] using hL.pow 2)
  let S := positiveSpectralSubspace (-M)
  let F := (L-Y).toLinearMap.rangeRestrict.domRestrict S
  have hf : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hxy : L (x:K) = Y (x:K) := sub_eq_zero.mp (congrArg Subtype.val hx)
    by_contra hn
    have hp := isPositive_positiveSpectralSubspace (-M) hm.neg x hn
    change 0 < (⟪(x:K), -M (x:K)⟫_ℂ).re at hp
    have hs := pow_le_pow_left₀ (norm_nonneg _) ((Y.le_opNorm (x:K)).trans
      (mul_le_mul_of_nonneg_right hy (norm_nonneg _))) 2
    rw [mul_pow] at hs
    simp only [M,inner_neg_right, sub_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      inner_sub_right, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
      hL.adjoint_eq, hxy, inner_self_eq_norm_sq_to_K, Complex.neg_re, Complex.sub_re] at hp
    change 0 < -(((T:ℂ)^2 * (‖(x:K)‖:ℂ)^2).re - ((‖Y (x:K)‖:ℂ)^2).re) at hp
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hp
    exact (not_lt_of_ge (neg_nonpos.mpr (sub_nonneg.mpr hs))) hp
  exact (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hf)).trans he

end HighDimensionalNeumannPolya
