module

public import HighDimensionalNeumannPolya.FrozenTrial

/-!
Positive-index transfer from a bounded trial operator to the genuine
Neumann form. The finite-dimensional image argument remains valid when
the full index or Neumann count is infinite.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem operatorIndex_le_formIndex_of_domination (Ω : Opens (Point d)) (p : ℝ)
    (A : H →L[ℂ] H) (J : H →ₗ[ℂ] Sobolev Ω)
    (hdom : ∀ f, (⟪f, A f⟫_ℂ).re ≤ 2 * positiveForm p (J f)) :
    operatorPositiveIndex A ≤ formIndex Ω p := by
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
    simp only [hu, positiveForm, mass, energy, map_zero,
      inner_zero_left, Complex.zero_re, mul_zero, sub_zero] at hp
    exact lt_irrefl 0 hp
  let T := S.map J
  let f : S →ₗ[ℂ] T := J.submoduleMap S
  have hfi : Function.Injective f := by
    intro u v huv
    apply hinj
    exact congrArg (fun w : T => (w : Sobolev Ω)) huv
  have hfs : Function.Surjective f := LinearMap.submoduleMap_surjective _ _
  let e : S ≃ₗ[ℂ] T := LinearEquiv.ofBijective f ⟨hfi, hfs⟩
  have hTfin : FiniteDimensional ℂ T := FiniteDimensional.of_surjective f hfs
  have hdim : Module.finrank ℂ S = Module.finrank ℂ T := e.finrank_eq
  have hT : IsPositiveSubspace p T := by
    intro v hv
    obtain ⟨u, hu⟩ := hfs v
    have hun : u ≠ 0 := by
      intro hz
      apply hv
      rw [← hu, hz, map_zero]
    have hp := lt_of_lt_of_le (hS u hun) (hdom (u : H))
    have hval : J (u : H) = (v : Sobolev Ω) :=
      congrArg (fun w : T => (w : Sobolev Ω)) hu
    rw [hval] at hp
    linarith only [hp]
  apply le_sSup
  exact ⟨T, hTfin, by rw [hdim], hT⟩

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem penalized_frozen_index_le_count (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (k g mc : FrequencyWeight d R) (p t l : ℝ) (hp : 0 < p)
    (hl : 0 ≤ l) (hmc : ∀ ξ, 0 ≤ mc.symbol ξ) (r : Point d) :
    operatorPositiveIndex (penalizedFrozen Ω R k g mc p t l r) ≤ count Ω p := by
  rw [count_eq_formIndex Ω hp]
  apply operatorIndex_le_formIndex_of_domination Ω p
    (penalizedFrozen Ω R k g mc p t l r) (frozenTrialLinear Ω hfinite R k r)
  intro f
  rw [penalized_frozen_square_completion Ω hfinite]
  have hpen : 0 ≤ l * (⟪f, mc.operator f⟫_ℂ).re :=
    mul_nonneg hl (mc.operator_nonnegative hmc f)
  have hs := sq_nonneg ‖FrozenTrial.gram (weightedRestriction Ω R k) f -
    frozenDenominator R g t r f‖
  linarith only [hs, hpen]

end HighDimensionalNeumannPolya.ComplexNeumann
