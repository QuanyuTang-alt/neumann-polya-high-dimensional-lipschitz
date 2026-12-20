module

public import HighDimensionalNeumannPolya.NuclearFiniteCoordinates
public import HighDimensionalNeumannPolya.PositiveSpectralSubspace

/-!
Every positive-threshold form index of a trace-class operator is finite.
A sufficiently accurate finite-coordinate approximation is injective
on every positive subspace, including the full strict spectral subspace
when the operator is self-adjoint.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem finiteCoordinates_injective_on_positiveSubspace
    (A : H →L[ℂ] H) {Λ : ℝ}
    {n : ℕ} (U : (Fin n → ℂ) →L[ℂ] H) (V : H →L[ℂ] (Fin n → ℂ))
    (herror : ‖A - U.comp V‖ < Λ)
    (S : Submodule ℂ H) (hS : IsOperatorPositiveSubspace (A - (Λ : ℂ) • 1) S) :
    Function.Injective (V.domRestrict S) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  by_contra hune
  have hVu : V (u : H) = 0 := hu
  have hAu : (A - U.comp V) (u : H) = A u := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, hVu, map_zero, sub_zero]
  have hp := hS u hune
  have hnorm : 0 < ‖(u : H)‖ := norm_pos_iff.mpr
    (fun hz => hune (Subtype.ext hz))
  have hbound : ‖A u‖ ≤ ‖A - U.comp V‖ * ‖(u : H)‖ := by
    rw [← hAu]
    exact (A - U.comp V).le_opNorm u
  have hi := re_inner_le_norm (𝕜 := ℂ) (u : H) (A u)
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hbound (norm_nonneg _))
  change (⟪(u : H), A u⟫_ℂ).re ≤
    ‖(u : H)‖ * (‖A - U.comp V‖ * ‖(u : H)‖) at hi'
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
    inner_smul_right, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hp
  have hinner : (⟪(u : H), (u : H)⟫_ℂ).re = ‖(u : H)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (u : H)
  rw [hinner] at hp
  have herr := mul_lt_mul_of_pos_right herror (sq_pos_of_pos hnorm)
  nlinarith only [hp, hi', herr]

theorem IsTraceClass.exists_positiveIndex_bound {A : H →L[ℂ] H}
    (hA : IsTraceClass A) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ n : ℕ, ∀ S : Submodule ℂ H,
      IsOperatorPositiveSubspace (A - (Λ : ℂ) • 1) S →
      FiniteDimensional ℂ S ∧ Module.finrank ℂ S ≤ n := by
  obtain ⟨n, U, V, herr⟩ := hA.exists_finite_coordinates hΛ
  refine ⟨n, fun S hS => ?_⟩
  have hinj := finiteCoordinates_injective_on_positiveSubspace A U V herr S hS
  let : FiniteDimensional ℂ S := FiniteDimensional.of_injective
    (V.domRestrict S).toLinearMap hinj
  refine ⟨inferInstance, ?_⟩
  have hr := LinearMap.finrank_le_finrank_of_injective (f := (V.domRestrict S).toLinearMap)
    hinj
  simpa only [Module.finrank_pi, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hr

theorem IsTraceClass.operatorPositiveIndex_lt_top {A : H →L[ℂ] H}
    (hA : IsTraceClass A) {Λ : ℝ} (hΛ : 0 < Λ) :
    operatorPositiveIndex (A - (Λ : ℂ) • 1) < ⊤ := by
  obtain ⟨n, hn⟩ := hA.exists_positiveIndex_bound hΛ
  apply lt_of_le_of_lt (b := (n : ℕ∞)) _ (ENat.natCast_lt_top n)
  apply sSup_le
  rintro m ⟨S, _hfin, rfl, hS⟩
  exact_mod_cast (hn S hS).2

theorem IsTraceClass.finiteDimensional_positiveSpectralSubspace
    {A : H →L[ℂ] H} (hA : IsTraceClass A) (hself : IsSelfAdjoint A)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    FiniteDimensional ℂ (positiveSpectralSubspace (A - (Λ : ℂ) • 1)) := by
  have hshift : IsSelfAdjoint (A - (Λ : ℂ) • 1) :=
    hself.sub ((show IsSelfAdjoint (Λ : ℂ) by simp [isSelfAdjoint_iff]).smul
      (IsSelfAdjoint.one (H →L[ℂ] H)))
  obtain ⟨n, hn⟩ := hA.exists_positiveIndex_bound hΛ
  exact (hn _ (isPositive_positiveSpectralSubspace _ hshift)).1

end HighDimensionalNeumannPolya
