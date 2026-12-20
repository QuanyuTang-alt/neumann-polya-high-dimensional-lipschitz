module

public import HighDimensionalNeumannPolya.FiniteCompressedSpectralTail
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
An actual orthogonal projection onto the span of the strict absolute
tail eigenvectors. Its range dimension equals the spectral count, so the
rational trace estimate also bounds the rank used by Schur truncation.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [FiniteDimensional ℂ K]

def finiteSpectralTailSubspace (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (T : ℝ) :
    Submodule ℂ K :=
  Submodule.span ℂ (Set.range fun i :
    {i : Fin (Module.finrank ℂ K) // T < |finiteSelfAdjointEigenvalues L hL i|} =>
      hL.isSymmetric.eigenvectorBasis rfl i.val)

def finiteSpectralTailProjection (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (T : ℝ) :
    K →L[ℂ] K :=
  (finiteSpectralTailSubspace L hL T).starProjection

theorem finiteSpectralTailSubspace_finrank (L : K →L[ℂ] K) (hL : IsSelfAdjoint L)
    (T : ℝ) :
    Module.finrank ℂ (finiteSpectralTailSubspace L hL T) =
      finiteAbsoluteSpectralCount L hL T := by
  classical
  unfold finiteSpectralTailSubspace
  have hi : LinearIndependent ℂ (fun i :
      {i : Fin (Module.finrank ℂ K) // T < |finiteSelfAdjointEigenvalues L hL i|} =>
        hL.isSymmetric.eigenvectorBasis rfl i.val) := by
    simpa only [Function.comp_def, OrthonormalBasis.coe_toBasis] using
      (hL.isSymmetric.eigenvectorBasis rfl).toBasis.linearIndependent.comp
        Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hi]
  simp [finiteAbsoluteSpectralCount, Fintype.card_subtype]

theorem finiteSpectralTailProjection_range (L : K →L[ℂ] K) (hL : IsSelfAdjoint L)
    (T : ℝ) :
    (finiteSpectralTailProjection L hL T).range = finiteSpectralTailSubspace L hL T :=
  Submodule.range_starProjection _

theorem finiteSpectralTailProjection_isSelfAdjoint (L : K →L[ℂ] K)
    (hL : IsSelfAdjoint L) (T : ℝ) :
    IsSelfAdjoint (finiteSpectralTailProjection L hL T) :=
  isSelfAdjoint_starProjection _

theorem finiteSpectralTailProjection_isIdempotent (L : K →L[ℂ] K)
    (hL : IsSelfAdjoint L) (T : ℝ) :
    IsIdempotentElem (finiteSpectralTailProjection L hL T) :=
  Submodule.isIdempotentElem_starProjection _

theorem finiteSpectralTailProjection_rank_le_twice_positiveTrace
    {L : K →L[ℂ] K} (hL : IsSelfAdjoint L) {T : ℝ} (hT : 0 < T) :
    (Module.finrank ℂ (finiteSpectralTailProjection L hL T).range : ℝ) ≤
      2 * (operatorTrace (compressedPositiveResolvent L T⁻¹)).re := by
  rw [finiteSpectralTailProjection_range, finiteSpectralTailSubspace_finrank]
  exact finiteAbsoluteSpectralCount_le_twice_positiveTrace hL hT

end HighDimensionalNeumannPolya
