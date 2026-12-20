module

public import HighDimensionalNeumannPolya.FiniteNuclearTrace
public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
Finite-dimensional resolvent traces on the actual primary decomposition.
The weights are dimensions of maximal generalized eigenspaces, so
nilpotent Jordan parts are retained without a diagonalizability premise.
-/

@[expose] public noncomputable section

open Module Set
open scoped Classical

namespace HighDimensionalNeumannPolya

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem primary_trace_mul (f g : End K V) (μ : K)
    (hc : Commute g f) (hn : IsNilpotent (f - algebraMap K (End K V) μ)) :
    LinearMap.trace K V (g * f) = μ * LinearMap.trace K V g :=
  LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent μ hc hn

theorem primary_trace_resolvent (f g : End K V) (μ c : K)
    (hc : Commute g f) (hn : IsNilpotent (f - algebraMap K (End K V) μ))
    (hr : g * (1 - c • f) = 1) (hd : 1 - c * μ ≠ 0) :
    LinearMap.trace K V (g * f) = μ * (finrank K V : K) / (1 - c * μ) := by
  have ht := primary_trace_mul f g μ hc hn
  have he := congrArg (LinearMap.trace K V) hr
  rw [mul_sub, mul_one, mul_smul_comm, map_sub, map_smul, LinearMap.trace_one] at he
  have he' : (1 - c * μ) * LinearMap.trace K V g = (finrank K V : K) := by
    rw [ht] at he
    calc
      _ = LinearMap.trace K V g - c * (μ * LinearMap.trace K V g) := by ring
      _ = _ := he
  rw [ht]
  apply (eq_div_iff hd).mpr
  calc
    _ = μ * ((1 - c * μ) * LinearMap.trace K V g) := by ring
    _ = _ := congrArg (fun x : K => μ * x) he'

theorem finitePrimaryDecomposition [IsAlgClosed K] (f : End K V) :
    DirectSum.IsInternal (fun μ : f.Eigenvalues => f.maxGenEigenspace μ.val) := by
  classical
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact f.independent_maxGenEigenspace.comp Subtype.val_injective
  · apply le_antisymm le_top
    rw [← f.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro μ
    by_cases hμ : f.HasEigenvalue μ
    · exact le_iSup (fun ν : f.Eigenvalues => f.maxGenEigenspace ν.val) ⟨μ, hμ⟩
    · have hb : f.maxGenEigenspace μ = ⊥ := by
        by_contra hn
        exact hμ ((show f.HasUnifEigenvalue μ ⊤ from hn).lt zero_lt_one)
      rw [hb]
      exact bot_le

theorem trace_eq_sum_primary_restrict [IsAlgClosed K] (f g : End K V)
    (hc : Commute f g) :
    LinearMap.trace K V g =
      ∑ μ : f.Eigenvalues, LinearMap.trace K (f.maxGenEigenspace μ.val)
        (g.restrict (f.mapsTo_maxGenEigenspace_of_comm hc μ.val)) := by
  classical
  exact LinearMap.trace_eq_sum_trace_restrict (finitePrimaryDecomposition f) _

theorem sum_primary_finrank [IsAlgClosed K] [CharZero K] (f : End K V) :
    ∑ μ : f.Eigenvalues, finrank K (f.maxGenEigenspace μ.val) = finrank K V := by
  have he := trace_eq_sum_primary_restrict f 1 (Commute.one_right f)
  have hr (μ : f.Eigenvalues) :
      (1 : End K V).restrict
        (f.mapsTo_maxGenEigenspace_of_comm (Commute.one_right f) μ.val) = 1 := by
    ext v
    rfl
  simp only [hr, LinearMap.trace_one] at he
  exact_mod_cast he.symm

theorem finite_trace_resolvent [IsAlgClosed K] (f g : End K V) (c : K)
    (hc : Commute f g) (hr : g * (1 - c • f) = 1)
    (hd : ∀ μ : f.Eigenvalues, 1 - c * μ.val ≠ 0) :
    LinearMap.trace K V (g * f) =
      ∑ μ : f.Eigenvalues,
        μ.val * (finrank K (f.maxGenEigenspace μ.val) : K) / (1 - c * μ.val) := by
  classical
  have hf' (μ : K) := f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ
  have hg' (μ : K) := f.mapsTo_maxGenEigenspace_of_comm hc μ
  have hgf' (μ : K) := (hg' μ).comp (hf' μ)
  rw [LinearMap.trace_eq_sum_trace_restrict (finitePrimaryDecomposition f)
    (fun μ : f.Eigenvalues => hgf' μ.val)]
  apply Finset.sum_congr rfl
  intro μ _
  change LinearMap.trace K (f.maxGenEigenspace μ.val)
    ((g ∘ₗ f).restrict (hgf' μ.val)) = _
  rw [LinearMap.restrict_comp (hf' μ.val) (hg' μ.val)]
  apply primary_trace_resolvent _ _ μ.val c
  · exact LinearMap.restrict_commute hc.symm _ _
  · exact f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ.val
  · ext v
    have he := congrArg (fun T : End K V => T (v : V)) hr
    exact he
  · exact hd μ

end HighDimensionalNeumannPolya
