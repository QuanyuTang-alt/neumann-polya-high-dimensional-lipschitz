module

public import HighDimensionalNeumannPolya.NuclearCompactness
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
Continuous operators are determined by their action on all eigenspaces
of a compact self-adjoint operator, including the zero eigenspace.
-/

@[expose] public noncomputable section

open Set

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem compactSelfAdjoint_eigenspaces_dense (A : H →L[ℂ] H)
    (hc : IsCompactOperator A) (hA : IsSelfAdjoint A) :
    Dense (Submodule.span ℂ (⋃ μ : ℂ,
      (Module.End.eigenspace A.toLinearMap μ : Set H)) : Set H) := by
  rw [← Submodule.iSup_eq_span, Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hA.isSymmetric

theorem compactSelfAdjoint_operator_ext (A : H →L[ℂ] H)
    (hc : IsCompactOperator A) (hA : IsSelfAdjoint A)
    {P Q : H →L[ℂ] H}
    (hPQ : ∀ (μ : ℂ) (v : H), A v = μ • v → P v = Q v) : P = Q := by
  apply ContinuousLinearMap.ext_on (compactSelfAdjoint_eigenspaces_dense A hc hA)
  intro v hv
  obtain ⟨μ, hμ⟩ := mem_iUnion.mp hv
  exact hPQ μ v (Module.End.mem_eigenspace_iff.mp hμ)

end HighDimensionalNeumannPolya
