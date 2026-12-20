module

public import HighDimensionalNeumannPolya.NuclearCompactness
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! A full Hilbert basis for a compact self-adjoint operator, including its kernel. -/

@[expose] public noncomputable section

open Set Module.End
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure TraceEigenbasis (A : H →L[ℂ] H) where
  ι : Type u
  b : HilbertBasis ι ℂ H
  val : ι → ℝ
  eigen : ∀ i, A (b i) = (val i : ℂ) • b i

theorem exists_traceEigenbasis {A : H →L[ℂ] H} (hc : IsCompactOperator A)
    (hA : IsSelfAdjoint A) : Nonempty (TraceEigenbasis A) := by
  classical
  let E (z : ℂ) := eigenspace A.toLinearMap z
  have hclosed (z : ℂ) : IsClosed (E z : Set H) := ContinuousLinearMap.isClosed_eigenspace A z
  let inst (z : ℂ) : CompleteSpace (E z) := (hclosed z).completeSpace_coe
  let I (z : ℂ) := (exists_hilbertBasis ℂ (E z)).choose
  let e (z : ℂ) : HilbertBasis (I z) ℂ (E z) := (exists_hilbertBasis ℂ (E z)).choose_spec.choose
  let v := fun a : Σ z : ℂ, I z => (e a.1 a.2 : H)
  have hv : Orthonormal ℂ v :=
    hA.isSymmetric.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (fun z => (e z).orthonormal)
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    have hle : (⨆ z, E z) ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
      refine iSup_le fun z => ?_
      intro x hx
      let y : E z := ⟨x, hx⟩
      have hs := (E z).subtypeL.hasSum ((e z).hasSum_repr y)
      refine mem_closure_of_tendsto hs (Filter.Eventually.of_forall ?_)
      intro s
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self
        (f := v) ⟨z,j⟩))
    rw [← Submodule.orthogonal_closure]
    exact eq_bot_mono (Submodule.orthogonal_le hle)
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hA.isSymmetric)
  let b := HilbertBasis.mkOfOrthogonalEqBot hv hsp
  refine ⟨⟨_, b, fun i => i.1.re, ?_⟩⟩
  intro i
  have hb : b i = v i := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv hsp) i
  have he : A (v i) = i.1 • v i := mem_eigenspace_iff.mp (e i.1 i.2).property
  have hspec : i.1 ∈ spectrum ℂ A := by
    have heig : HasEigenvalue A.toLinearMap i.1 :=
      hasEigenvalue_of_hasEigenvector ⟨(e i.1 i.2).property, hv.ne_zero i⟩
    rw [ContinuousLinearMap.spectrum_eq]
    exact heig.mem_spectrum
  rw [hb, he, ← hA.mem_spectrum_eq_re hspec]

def IsTraceClass.eigenbasis {A : H →L[ℂ] H} (hc : IsTraceClass A) (hA : IsSelfAdjoint A) :
    TraceEigenbasis A :=
  Classical.choice (exists_traceEigenbasis hc.isCompactOperator hA)

def realDiagonal (A : H →L[ℂ] H) (u : H) : ℝ := (⟪u, A u⟫_ℂ).re

theorem hasSum_realDiagonal {ι : Type*} {A : H →L[ℂ] H} (hA : IsTraceClass A)
    (b : HilbertBasis ι ℂ H) :
    HasSum (fun i => realDiagonal A (b i)) (operatorTrace A).re := by
  rw [operatorTrace_eq_diagonal_tsum hA b]
  exact Complex.hasSum_re (hA.summable_norm_diagonal b).of_norm.hasSum

namespace TraceEigenbasis

variable {A : H →L[ℂ] H} (e : TraceEigenbasis A)

omit [CompleteSpace H] in
theorem norm_eq_one (i : e.ι) : ‖e.b i‖ = 1 := e.b.orthonormal.1 i

omit [CompleteSpace H] in
theorem diagonal (i : e.ι) : realDiagonal A (e.b i) = e.val i := by
  rw [realDiagonal, e.eigen i, inner_smul_right, inner_self_eq_norm_sq_to_K, e.norm_eq_one i]
  simp

omit [CompleteSpace H] in
theorem nonneg (hp : A.IsPositive) (i : e.ι) : 0 ≤ e.val i := by
  rw [← e.diagonal i]
  exact hp.re_inner_nonneg_right _

theorem hasSum_val (hc : IsTraceClass A) : HasSum e.val (operatorTrace A).re := by
  simpa only [e.diagonal] using hasSum_realDiagonal hc e.b

end TraceEigenbasis

end HighDimensionalNeumannPolya
