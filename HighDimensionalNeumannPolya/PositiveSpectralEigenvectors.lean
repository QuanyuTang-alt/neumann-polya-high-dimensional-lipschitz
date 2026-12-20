module

public import HighDimensionalNeumannPolya.PositiveSpectralSubspace

/-!
The strict positive spectral subspace is invariant, and contains every
eigenvector with positive real eigenvalue. These properties follow
directly from the positive and negative parts and their annihilation.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positiveSpectralSubspace_invariant (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) {v : H} (hv : v ∈ positiveSpectralSubspace A) :
    A v ∈ positiveSpectralSubspace A := by
  have hc : A * A⁺ = A⁺ * A := by
    calc
      _ = (A⁺ - A⁻) * A⁺ :=
        congrArg (fun T : H →L[ℂ] H => T * A⁺) (CFC.posPart_sub_negPart A hA).symm
      _ = A⁺ * A⁺ := by rw [sub_mul, CFC.negPart_mul_posPart, sub_zero]
      _ = A⁺ * (A⁺ - A⁻) := by rw [mul_sub, CFC.posPart_mul_negPart, sub_zero]
      _ = _ := congrArg (fun T : H →L[ℂ] H => A⁺ * T) (CFC.posPart_sub_negPart A hA)
  have hr : A⁺.range ≤ (positiveSpectralSubspace A).comap A.toLinearMap := by
    rintro _ ⟨u, rfl⟩
    change A (A⁺ u) ∈ positiveSpectralSubspace A
    have he := congrArg (fun T : H →L[ℂ] H => T u) hc
    change A (A⁺ u) = A⁺ (A u) at he
    rw [he]
    exact A⁺.range.le_topologicalClosure ⟨A u, rfl⟩
  have hclosed : IsClosed ((positiveSpectralSubspace A).comap A.toLinearMap : Set H) :=
    A⁺.range.isClosed_topologicalClosure.preimage A.continuous
  exact A⁺.range.topologicalClosure_minimal hr hclosed hv

theorem positiveSpectralSubspace_eigenvector_mem (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) {μ : ℝ} (hμ : 0 < μ)
    {v : H} (heigen : A v = (μ : ℂ) • v) :
    v ∈ positiveSpectralSubspace A := by
  have hm : A⁻ * A = -(A⁻ * A⁻) := by
    conv_lhs => rhs; rw [← CFC.posPart_sub_negPart A hA]
    rw [mul_sub, CFC.negPart_mul_posPart, zero_sub]
  have hv := congrArg (fun T : H →L[ℂ] H => T v) hm
  change A⁻ (A v) = -A⁻ (A⁻ v) at hv
  rw [heigen, map_smul] at hv
  have hw : A⁻ (A⁻ v) = -((μ : ℂ) • (A⁻ v)) := by
    simpa only [neg_neg] using (congrArg Neg.neg hv).symm
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CFC.negPart_nonneg A)).re_inner_nonneg_right (A⁻ v)
  change 0 ≤ (⟪A⁻ v, A⁻ (A⁻ v)⟫_ℂ).re at hp
  rw [hw, inner_neg_right, inner_smul_right] at hp
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hp
  have hinner : (⟪A⁻ v, A⁻ v⟫_ℂ).re = ‖A⁻ v‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (A⁻ v)
  rw [hinner] at hp
  have hz : A⁻ v = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    by_contra! hn
    exact not_le_of_gt (mul_pos hμ (sq_pos_of_pos hn)) (neg_nonneg.mp hp)
  have hplus : A⁺ v = (μ : ℂ) • v := by
    have h := congrArg (fun T : H →L[ℂ] H => T v) (CFC.posPart_sub_negPart A hA)
    change A⁺ v - A⁻ v = A v at h
    simpa only [hz, sub_zero, heigen] using h
  apply A⁺.range.le_topologicalClosure
  refine ⟨(μ⁻¹ : ℂ) • v, ?_⟩
  change A⁺ ((μ⁻¹ : ℂ) • v) = v
  rw [ContinuousLinearMap.map_smul, hplus, smul_smul, inv_mul_cancel₀
    (show (μ : ℂ) ≠ 0 by exact_mod_cast hμ.ne'), one_smul]

end HighDimensionalNeumannPolya
