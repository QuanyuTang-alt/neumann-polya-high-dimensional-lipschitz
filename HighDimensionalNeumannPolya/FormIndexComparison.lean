module

public import HighDimensionalNeumannPolya.PositiveSpectralSubspace

/-!
The strict index of a real form, defined through finite-dimensional
positive subspaces. Linear pullback comparisons allow infinite indices.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]

def IsStrictFormPositiveSubspace (q : H → ℝ) (S : Submodule ℂ H) : Prop :=
  ∀ u : S, u ≠ 0 → 0 < q (u : H)

def strictFormIndex (q : H → ℝ) : ℕ∞ :=
  sSup {n | ∃ S : Submodule ℂ H, FiniteDimensional ℂ S ∧
    n = (Module.finrank ℂ S : ℕ∞) ∧ IsStrictFormPositiveSubspace q S}

theorem strictFormIndex_le_of_pullback (q : H → ℝ) (r : K → ℝ)
    (J : H →ₗ[ℂ] K) (hr : r 0 = 0)
    (hpos : ∀ u, 0 < q u → 0 < r (J u)) :
    strictFormIndex q ≤ strictFormIndex r := by
  apply sSup_le
  rintro n ⟨S, hfin, rfl, hS⟩
  let : FiniteDimensional ℂ S := hfin
  have hinj : Function.Injective (J.domRestrict S) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra hun
    have hp := hpos (u : H) (hS u hun)
    change J (u : H) = 0 at hu
    rw [hu, hr] at hp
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
  have hT : IsStrictFormPositiveSubspace r T := by
    intro v hv
    obtain ⟨u, hu⟩ := hfs v
    have hun : u ≠ 0 := by
      intro hz
      apply hv
      rw [← hu, hz, map_zero]
    have hp := hpos (u : H) (hS u hun)
    have hval : J (u : H) = (v : K) := congrArg (fun w : T => (w : K)) hu
    rwa [hval] at hp
  apply le_sSup
  exact ⟨T, hTfin, by rw [hdim], hT⟩

end HighDimensionalNeumannPolya
