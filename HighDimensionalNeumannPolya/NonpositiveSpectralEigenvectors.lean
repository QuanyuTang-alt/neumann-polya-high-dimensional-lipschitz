module

public import HighDimensionalNeumannPolya.NuclearRealSpectralSeparation

/-!
Eigenvectors with nonpositive real eigenvalue lie in the orthogonal
complement of the actual positive spectral subspace. Consequently
the upper-threshold projection kills every lower eigenvector.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positiveSpectralSubspace_eigenvector_orthogonal (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) {μ : ℝ} (hμ : μ ≤ 0)
    {v : H} (heigen : A v = (μ : ℂ) • v) :
    v ∈ (positiveSpectralSubspace A)ᗮ := by
  have hc : A * A⁺ = A⁺ * A := by
    calc
      _ = (A⁺ - A⁻) * A⁺ :=
        congrArg (fun T : H →L[ℂ] H => T * A⁺) (CFC.posPart_sub_negPart A hA).symm
      _ = A⁺ * A⁺ := by rw [sub_mul, CFC.negPart_mul_posPart, sub_zero]
      _ = A⁺ * (A⁺ - A⁻) := by rw [mul_sub, CFC.posPart_mul_negPart, sub_zero]
      _ = _ := congrArg (fun T : H →L[ℂ] H => A⁺ * T) (CFC.posPart_sub_negPart A hA)
  have hm : A⁺ v ∈ positiveSpectralSubspace A :=
    A⁺.range.le_topologicalClosure ⟨v, rfl⟩
  have hev : A (A⁺ v) = (μ : ℂ) • (A⁺ v) := by
    have h := congrArg (fun T : H →L[ℂ] H => T v) hc
    change A (A⁺ v) = A⁺ (A v) at h
    rw [h, heigen, map_smul]
  have hz : A⁺ v = 0 := by
    by_contra hn
    have hs : (⟨A⁺ v, hm⟩ : positiveSpectralSubspace A) ≠ 0 := by
      intro h
      exact hn (congrArg (fun u : positiveSpectralSubspace A => (u : H)) h)
    have hp := isPositive_positiveSpectralSubspace A hA ⟨A⁺ v, hm⟩ hs
    change 0 < (⟪A⁺ v, A (A⁺ v)⟫_ℂ).re at hp
    rw [hev, inner_smul_right] at hp
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hp
    have hi : (⟪A⁺ v, A⁺ v⟫_ℂ).re = ‖A⁺ v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hi] at hp
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hμ (sq_nonneg _))) hp
  rw [positiveSpectralSubspace_orthogonal]
  exact hz

theorem positiveThresholdSpectralSubspace_eigenvector_orthogonal
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) {Λ μ : ℝ} (hμ : μ ≤ Λ)
    {v : H} (heigen : A v = (μ : ℂ) • v) :
    v ∈ (positiveSpectralSubspace (A - (Λ : ℂ) • 1))ᗮ := by
  apply positiveSpectralSubspace_eigenvector_orthogonal
    (A - (Λ : ℂ) • 1) (selfAdjoint_real_shift A hA Λ) (sub_nonpos.mpr hμ)
  simp only [sub_apply, smul_apply, one_apply_eq_self, heigen, ← sub_smul,
    Complex.ofReal_sub]

end HighDimensionalNeumannPolya
