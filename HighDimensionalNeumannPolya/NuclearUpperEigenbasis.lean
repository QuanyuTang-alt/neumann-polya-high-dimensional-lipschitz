module

public import HighDimensionalNeumannPolya.NuclearRealSpectralSeparation
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
The upper spectral subspace of a self-adjoint trace-class operator has
an actual finite orthonormal eigenbasis. Its dimension is the strict
threshold form index, and the complementary quadratic form is bounded
by the threshold.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem upperSpectralSubspace_complement_form_le (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (Λ : ℝ) {v : H}
    (hv : v ∈ (positiveSpectralSubspace (A - (Λ : ℂ) • 1))ᗮ) :
    (⟪v, A v⟫_ℂ).re ≤ Λ * ‖v‖ ^ 2 := by
  have h := nonpos_on_positiveSpectralSubspace_orthogonal
    (A - (Λ : ℂ) • 1) (selfAdjoint_real_shift A hA Λ) hv
  change (⟪v, (A - (Λ : ℂ) • 1) v⟫_ℂ).re ≤ 0 at h
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
    inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h
  have hi : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [hi] at h
  exact sub_nonpos.mp h

theorem IsTraceClass.operatorPositiveIndex_eq_upperFinrank {A : H →L[ℂ] H}
    (htrace : IsTraceClass A) (hA : IsSelfAdjoint A) {Λ : ℝ} (hΛ : 0 < Λ) :
    operatorPositiveIndex (A - (Λ : ℂ) • 1) =
      (Module.finrank ℂ (positiveSpectralSubspace (A - (Λ : ℂ) • 1)) : ℕ∞) := by
  let : FiniteDimensional ℂ (positiveSpectralSubspace (A - (Λ : ℂ) • 1)) :=
    htrace.finiteDimensional_positiveSpectralSubspace hA hΛ
  rw [operatorPositiveIndex_eq_spectral_dimension _ (selfAdjoint_real_shift A hA Λ),
    extendedDimension, ← Module.finrank_eq_rank]
  simp only [Cardinal.toENat_nat]

theorem IsTraceClass.exists_upperEigenbasis {A : H →L[ℂ] H}
    (htrace : IsTraceClass A) (hA : IsSelfAdjoint A) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ (n : ℕ)
      (e : OrthonormalBasis (Fin n) ℂ (positiveSpectralSubspace (A - (Λ : ℂ) • 1)))
      (ν : Fin n → ℝ),
      n = Module.finrank ℂ (positiveSpectralSubspace (A - (Λ : ℂ) • 1)) ∧
      Antitone ν ∧ ∀ i, Λ < ν i ∧ A (e i) = (ν i : ℂ) • (e i : H) := by
  let S := positiveSpectralSubspace (A - (Λ : ℂ) • 1)
  let : FiniteDimensional ℂ S :=
    htrace.finiteDimensional_positiveSpectralSubspace hA hΛ
  let T : S →L[ℂ] S :=
    A.restrict (fun _ hv => positiveThresholdSpectralSubspace_invariant A hA Λ hv)
  have hT : T.toLinearMap.IsSymmetric := by
    intro u v
    change ⟪A (u : H), (v : H)⟫_ℂ = ⟪(u : H), A (v : H)⟫_ℂ
    exact hA.isSymmetric u v
  let e := hT.eigenvectorBasis rfl
  let ν := hT.eigenvalues rfl
  refine ⟨Module.finrank ℂ S, e, ν, rfl, hT.eigenvalues_antitone rfl, fun i => ?_⟩
  have he : A (e i) = (ν i : ℂ) • (e i : H) :=
    congrArg (fun u : S => (u : H)) (hT.apply_eigenvectorBasis rfl i)
  refine ⟨?_, he⟩
  have hp := isPositive_positiveSpectralSubspace (A - (Λ : ℂ) • 1)
    (selfAdjoint_real_shift A hA Λ) (e i) (e.orthonormal.ne_zero i)
  change 0 < (⟪(e i : H), (A - (Λ : ℂ) • 1) (e i)⟫_ℂ).re at hp
  simp only [sub_apply, smul_apply, one_apply_eq_self, he, inner_sub_right,
    inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hp
  have hi : (⟪(e i : H), (e i : H)⟫_ℂ).re = 1 := by
    calc
      _ = ‖(e i : H)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (e i : H)
      _ = 1 := by
        change ‖e i‖ ^ 2 = 1
        rw [e.norm_eq_one, one_pow]
  rw [hi] at hp
  simpa only [mul_one, sub_pos] using hp

end HighDimensionalNeumannPolya
