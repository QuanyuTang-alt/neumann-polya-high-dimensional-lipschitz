module

public import HighDimensionalNeumannPolya.PositiveSpectralSubspace

/-!
The strictly positive indices of shifted `J† J` and `J J†` agree above
a positive threshold. The proof uses Cauchy--Schwarz on actual positive
subspaces, and remains valid for infinite indices.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ H] [InnerProductSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K]

def shiftedGram (J : H →L[ℂ] K) (q : ℝ) : H →L[ℂ] H :=
  (q : ℂ) • (J.adjoint.comp J) - ContinuousLinearMap.id ℂ H

theorem shiftedGram_inner (J : H →L[ℂ] K) (q : ℝ) (u : H) :
    (⟪u, shiftedGram J q u⟫_ℂ).re = q * ‖J u‖ ^ 2 - ‖u‖ ^ 2 := by
  simp only [shiftedGram, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, inner_sub_right,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change q * RCLike.re (inner ℂ (J u) (J u)) -
    RCLike.re (inner ℂ u u) = _
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq]

theorem shiftedGram_selfAdjoint (J : H →L[ℂ] K) (q : ℝ) :
    IsSelfAdjoint (shiftedGram J q) := by
  have hgram : (J.adjoint.comp J).IsPositive := by
    constructor
    · intro u v
      change ⟪J.adjoint (J u), v⟫_ℂ = ⟪u, J.adjoint (J v)⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    · intro u
      change 0 ≤ (⟪J.adjoint (J u), u⟫_ℂ).re
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact inner_self_nonneg (𝕜 := ℂ) (x := J u)
  have hq : IsSelfAdjoint (q : ℂ) := by simp [isSelfAdjoint_iff]
  exact (hq.smul hgram.isSelfAdjoint).sub
    (IsSelfAdjoint.one (H →L[ℂ] H))

theorem shiftedGram_positive_image (J : H →L[ℂ] K) {q : ℝ} (hq : 0 < q) {u : H}
    (hu : 0 < (⟪u, shiftedGram J q u⟫_ℂ).re) :
    0 < (⟪J u, shiftedGram J.adjoint q (J u)⟫_ℂ).re := by
  rw [shiftedGram_inner] at hu ⊢
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hC : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hM : 0 < ‖J u‖ ^ 2 := by nlinarith only [hu, hq, hC]
  have hcs : ‖J u‖ ^ 2 ≤ ‖u‖ * ‖J.adjoint (J u)‖ := by
    have h := re_inner_le_norm (𝕜 := ℂ) u (J.adjoint (J u))
    rwa [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq] at h
  have hs : (‖J u‖ ^ 2) ^ 2 ≤ ‖u‖ ^ 2 * ‖J.adjoint (J u)‖ ^ 2 := by
    nlinarith only [hcs, norm_nonneg u, norm_nonneg (J.adjoint (J u)), hM]
  have hp : 0 < (q * ‖J u‖ ^ 2 - ‖u‖ ^ 2) * ‖J u‖ ^ 2 := mul_pos hu hM
  have hc : 0 ≤ q * (‖u‖ ^ 2 * ‖J.adjoint (J u)‖ ^ 2 - (‖J u‖ ^ 2) ^ 2) :=
    mul_nonneg hq.le (sub_nonneg.mpr hs)
  nlinarith only [hp, hc, hC]

theorem shiftedGram_injective_on_positive_subspace (J : H →L[ℂ] K)
    (q : ℝ) (S : Submodule ℂ H) (hS : IsOperatorPositiveSubspace (shiftedGram J q) S) :
    Function.Injective (J.domRestrict S) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  by_contra hn
  have h := hS u hn
  rw [shiftedGram_inner] at h
  change J (u : H) = 0 at hu
  rw [hu, norm_zero, zero_pow (by norm_num), mul_zero, zero_sub] at h
  exact (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg ‖(u : H)‖))) h

theorem shiftedGram_index_le_adjoint (J : H →L[ℂ] K) {q : ℝ} (hq : 0 < q) :
    operatorPositiveIndex (shiftedGram J q) ≤
      operatorPositiveIndex (shiftedGram J.adjoint q) := by
  apply sSup_le
  rintro n ⟨S, hfin, rfl, hS⟩
  let : FiniteDimensional ℂ S := hfin
  let T := S.map J.toLinearMap
  let f : S →ₗ[ℂ] T := J.toLinearMap.submoduleMap S
  have hinj : Function.Injective f := by
    intro u v huv
    apply shiftedGram_injective_on_positive_subspace J q S hS
    exact congrArg (fun w : T => (w : K)) huv
  have hsurj : Function.Surjective f := LinearMap.submoduleMap_surjective _ _
  let e : S ≃ₗ[ℂ] T := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  have hTfin : FiniteDimensional ℂ T := FiniteDimensional.of_surjective f hsurj
  have hdim : Module.finrank ℂ S = Module.finrank ℂ T := e.finrank_eq
  have hT : IsOperatorPositiveSubspace (shiftedGram J.adjoint q) T := by
    intro v hv
    obtain ⟨u, hu⟩ := hsurj v
    have hun : u ≠ 0 := by
      intro hz
      apply hv
      rw [← hu, hz, map_zero]
    have h := shiftedGram_positive_image J hq (hS u hun)
    have hval : J (u : H) = (v : K) := congrArg (fun w : T => (w : K)) hu
    rwa [hval] at h
  apply le_sSup
  exact ⟨T, hTfin, by rw [hdim], hT⟩

theorem shiftedGram_index_eq_adjoint (J : H →L[ℂ] K) {q : ℝ} (hq : 0 < q) :
    operatorPositiveIndex (shiftedGram J q) =
      operatorPositiveIndex (shiftedGram J.adjoint q) := by
  apply le_antisymm (shiftedGram_index_le_adjoint J hq)
  simpa only [ContinuousLinearMap.adjoint_adjoint] using shiftedGram_index_le_adjoint J.adjoint hq

end HighDimensionalNeumannPolya
