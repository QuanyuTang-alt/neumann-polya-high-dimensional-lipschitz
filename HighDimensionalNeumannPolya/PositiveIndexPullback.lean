module

public import HighDimensionalNeumannPolya.OriginalCutoffLift

/-!
Strict positive indices decrease under domination by a linear pullback.
This finite-dimensional image argument permits infinite indices and
gives the exact zero-extension and contraction comparisons above one.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ H] [InnerProductSpace ℂ K]

theorem operatorPositiveIndex_le_of_pullback (A : H →L[ℂ] H)
    (B : K →L[ℂ] K) (J : H →ₗ[ℂ] K)
    (hdom : ∀ u, (⟪u, A u⟫_ℂ).re ≤ (⟪J u, B (J u)⟫_ℂ).re) :
    operatorPositiveIndex A ≤ operatorPositiveIndex B := by
  apply sSup_le
  rintro n ⟨S, hfin, rfl, hS⟩
  let : FiniteDimensional ℂ S := hfin
  have hinj : Function.Injective (J.domRestrict S) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra hun
    have hp := lt_of_lt_of_le (hS u hun) (hdom (u : H))
    change J (u : H) = 0 at hu
    simp only [hu, inner_zero_left, Complex.zero_re] at hp
    exact lt_irrefl 0 hp
  let T := S.map J
  let f : S →ₗ[ℂ] T := J.submoduleMap S
  have hfi : Function.Injective f := by
    intro u v huv
    apply hinj
    exact congrArg (fun w : T => (w : K)) huv
  have hfs : Function.Surjective f := LinearMap.submoduleMap_surjective _ _
  let e : S ≃ₗ[ℂ] T := LinearEquiv.ofBijective f ⟨hfi, hfs⟩
  have hTfin : FiniteDimensional ℂ T := FiniteDimensional.of_surjective f hfs
  have hdim : Module.finrank ℂ S = Module.finrank ℂ T := e.finrank_eq
  have hT : IsOperatorPositiveSubspace B T := by
    intro v hv
    obtain ⟨u, hu⟩ := hfs v
    have hun : u ≠ 0 := by
      intro hz
      apply hv
      rw [← hu, hz, map_zero]
    have hp := lt_of_lt_of_le (hS u hun) (hdom (u : H))
    have hval : J (u : H) = (v : K) := congrArg (fun w : T => (w : K)) hu
    rwa [hval] at hp
  apply le_sSup
  exact ⟨T, hTfin, by rw [hdim], hT⟩

variable [CompleteSpace H]

theorem operatorPositiveIndex_contraction_sub_one_le (A C : H →L[ℂ] H)
    (hC : IsSelfAdjoint C) (hnC : ∀ u, ‖C u‖ ≤ ‖u‖) :
    operatorPositiveIndex (C * A * C - 1) ≤ operatorPositiveIndex (A - 1) := by
  apply operatorPositiveIndex_le_of_pullback _ _ C.toLinearMap
  intro u
  simp only [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re]
  rw [selfAdjoint_congruence_inner C A hC]
  have hnorm (v : H) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    change RCLike.re (inner ℂ v v) = _
    rw [inner_self_eq_norm_sq]
  rw [hnorm, hnorm]
  exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) (hnC u) 2) _

open ComplexNeumann

theorem operatorPositiveIndex_frequencyLift_sub_one_le {d : ℕ} (R : ℝ≥0)
    (A : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R) :
    operatorPositiveIndex (frequencyLift R A - 1) ≤ operatorPositiveIndex (A - 1) :=
  operatorPositiveIndex_le_of_pullback _ _ (frequencyProjection R).toLinearMap
    (frequencyLift_sub_one_inner_le R A)

end HighDimensionalNeumannPolya
