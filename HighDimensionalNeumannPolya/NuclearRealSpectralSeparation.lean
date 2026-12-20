module

public import HighDimensionalNeumannPolya.NuclearCompactness
public import HighDimensionalNeumannPolya.NuclearPositiveIndex
public import HighDimensionalNeumannPolya.PositiveSpectralEigenvectors
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
A self-adjoint trace-class operator has a finite-dimensional invariant
subspace containing every eigenvector above a positive threshold.
In particular its real spectrum above that threshold is finite.
-/

@[expose] public noncomputable section

open Set
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem selfAdjoint_real_shift (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (Λ : ℝ) :
    IsSelfAdjoint (A - (Λ : ℂ) • 1) :=
  hA.sub ((show IsSelfAdjoint (Λ : ℂ) by simp [isSelfAdjoint_iff]).smul
    (IsSelfAdjoint.one (H →L[ℂ] H)))

theorem positiveThresholdSpectralSubspace_invariant (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (Λ : ℝ)
    {v : H} (hv : v ∈ positiveSpectralSubspace (A - (Λ : ℂ) • 1)) :
    A v ∈ positiveSpectralSubspace (A - (Λ : ℂ) • 1) := by
  have hb := positiveSpectralSubspace_invariant (A - (Λ : ℂ) • 1)
    (selfAdjoint_real_shift A hA Λ) hv
  have h := (positiveSpectralSubspace (A - (Λ : ℂ) • 1)).add_mem hb
    ((positiveSpectralSubspace (A - (Λ : ℂ) • 1)).smul_mem (Λ : ℂ) hv)
  simpa only [sub_apply, smul_apply, one_apply_eq_self, sub_add_cancel] using h

theorem positiveThresholdSpectralSubspace_eigenvector_mem (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) {Λ μ : ℝ} (hμ : Λ < μ)
    {v : H} (heigen : A v = (μ : ℂ) • v) :
    v ∈ positiveSpectralSubspace (A - (Λ : ℂ) • 1) := by
  apply positiveSpectralSubspace_eigenvector_mem (A - (Λ : ℂ) • 1)
    (selfAdjoint_real_shift A hA Λ) (sub_pos.mpr hμ)
  simp only [sub_apply, smul_apply, one_apply_eq_self, heigen, ← sub_smul,
    Complex.ofReal_sub]

theorem IsTraceClass.real_spectrum_above_finite {A : H →L[ℂ] H}
    (htrace : IsTraceClass A) (hA : IsSelfAdjoint A) {Λ : ℝ} (hΛ : 0 < Λ) :
    {μ : ℝ | Λ < μ ∧ (μ : ℂ) ∈ spectrum ℂ A}.Finite := by
  let S := positiveSpectralSubspace (A - (Λ : ℂ) • 1)
  let : FiniteDimensional ℂ S :=
    htrace.finiteDimensional_positiveSpectralSubspace hA hΛ
  let T : S →L[ℂ] S :=
    A.restrict (fun _ hv => positiveThresholdSpectralSubspace_invariant A hA Λ hv)
  have hfinite : (Complex.ofReal ⁻¹' spectrum ℂ T.toLinearMap).Finite :=
    Set.Finite.preimage Complex.ofReal_injective.injOn (Module.End.finite_spectrum T.toLinearMap)
  apply hfinite.subset
  intro μ hμ
  have hμ₀ : (μ : ℂ) ≠ 0 := by exact_mod_cast (hΛ.trans hμ.1).ne'
  obtain ⟨v, hv, hv₀⟩ :=
    ((htrace.hasEigenvalue_iff_mem_spectrum hμ₀).mpr hμ.2).exists_hasEigenvector
  have hev : A v = (μ : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
  have hmem : v ∈ S := positiveThresholdSpectralSubspace_eigenvector_mem A hA hμ.1 hev
  have hTv : T ⟨v, hmem⟩ = (μ : ℂ) • (⟨v, hmem⟩ : S) := Subtype.ext hev
  have hvS : (⟨v, hmem⟩ : S) ≠ 0 := by
    intro h
    exact hv₀ (congrArg (fun u : S => (u : H)) h)
  exact (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hTv, hvS⟩).mem_spectrum

end HighDimensionalNeumannPolya
