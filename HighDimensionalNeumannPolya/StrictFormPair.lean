module

public import HighDimensionalNeumannPolya.FormIndexComparison

/-! Finite-dimensional product tests for the strict form index.
The target may have a nullspace and the linear maps need not be
injective on their full source spaces. -/

@[expose] public noncomputable section
open scoped ENNReal
namespace HighDimensionalNeumannPolya

variable {H K V : Type*} [AddCommGroup H] [Module ℂ H]
  [AddCommGroup K] [Module ℂ K] [AddCommGroup V] [Module ℂ V]

theorem strictFormIndex_ge_finrank (q : H → ℝ) [FiniteDimensional ℂ H]
    (h : ∀ u, u ≠ 0 → 0 < q u) : (Module.finrank ℂ H : ℕ∞) ≤ strictFormIndex q := by
  apply le_sSup
  exact ⟨⊤,inferInstance,by rw [finrank_top],fun u hu =>
    h _ (fun he => hu (Subtype.ext he))⟩

theorem strictFormIndex_pair_le {q : H → ℝ} {r : K → ℝ} {s : V → ℝ}
    (hq : q 0 = 0) (hr : r 0 = 0) (hs : s 0 = 0)
    (A : H →ₗ[ℂ] V) (B : K →ₗ[ℂ] V) (hp : ∀ u v, s (A u + B v) = q u + r v)
    (S : Submodule ℂ H) (T : Submodule ℂ K)
    [FiniteDimensional ℂ S] [FiniteDimensional ℂ T]
    (hS : IsStrictFormPositiveSubspace q S) (hT : IsStrictFormPositiveSubspace r T) :
    ((Module.finrank ℂ S + Module.finrank ℂ T : ℕ) : ℕ∞) ≤ strictFormIndex s := by
  let J : S × T →ₗ[ℂ] V := LinearMap.coprod (A.comp S.subtype) (B.comp T.subtype)
  rw [← Module.finrank_prod]
  apply le_trans _ (strictFormIndex_le_of_pullback (s ∘ J) s J hs (fun _ => id))
  apply strictFormIndex_ge_finrank
  rintro ⟨u,v⟩ h
  change 0 < s (A u + B v)
  rw [hp]
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun he => h (by rw [hu,he]; rfl)
    rw [hu,Submodule.coe_zero,hq,zero_add]
    exact hT v hv
  by_cases hv : v = 0
  · rw [hv,Submodule.coe_zero,hr,add_zero]
    exact hS u hu
  exact add_pos (hS u hu) (hT v hv)

theorem strictFormIndex_sub_le {q : H → ℝ} {r : K → ℝ} {s : V → ℝ}
    (hq : q 0 = 0) (hr : r 0 = 0) (hs : s 0 = 0)
    (A : H →ₗ[ℂ] V) (B : K →ₗ[ℂ] V) (hp : ∀ u v, s (A u + B v) = q u + r v)
    {n : ℕ} (hn : strictFormIndex s ≤ n) (T : Submodule ℂ K)
    [FiniteDimensional ℂ T] (hT : IsStrictFormPositiveSubspace r T) :
    strictFormIndex q ≤ ((n - Module.finrank ℂ T : ℕ) : ℕ∞) ∧ Module.finrank ℂ T ≤ n := by
  have hi (S : Submodule ℂ H) [FiniteDimensional ℂ S] (hS : IsStrictFormPositiveSubspace q S) :
      Module.finrank ℂ S + Module.finrank ℂ T ≤ n := by
    exact_mod_cast (strictFormIndex_pair_le hq hr hs A B hp S T hS hT).trans hn
  constructor
  · apply sSup_le
    rintro _ ⟨S,hfin,rfl,hS⟩
    exact_mod_cast (show Module.finrank ℂ S ≤ n - Module.finrank ℂ T by
      have := hi S hS
      omega)
  · have h := hi ⊥ (fun u hu => (hu (Subsingleton.elim _ _)).elim)
    omega

end HighDimensionalNeumannPolya
