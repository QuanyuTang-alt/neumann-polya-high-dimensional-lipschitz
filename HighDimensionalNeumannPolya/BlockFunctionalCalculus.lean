module

public import HighDimensionalNeumannPolya.SmoothLinearTrace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi

/-! Functional calculus of actual diagonal Hilbert-space blocks. -/

@[expose] public noncomputable section

open TopologicalSpace
open scoped NNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def blockDiagonalHom :
    ((H →L[ℂ] H) × (H →L[ℂ] H)) →⋆ₐ[ℂ] (HilbertDouble H →L[ℂ] HilbertDouble H) where
  toFun p := blockOperator p.1 0 0 p.2
  map_zero' := blockOperator_zero
  map_one' := blockOperator_one
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add]
    rw [blockOperator_add]
    simp only [add_zero]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul]
    rw [blockOperator_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
  commutes' z := by
    apply ContinuousLinearMap.ext
    intro v
    apply hilbertDouble_ext <;> simp [blockOperator_fst, blockOperator_snd]
  map_star' p := by
    change blockOperator p.1.adjoint 0 0 p.2.adjoint =
      (blockOperator p.1 0 0 p.2).adjoint
    rw [blockOperator_adjoint, map_zero]

omit [CompleteSpace H] in
theorem blockSecond_norm_le (A : H →L[ℂ] H) :
    ‖blockOperator 0 0 0 A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have he : blockOperator 0 0 0 A v = hilbertSecondInclusion (A v.snd) := by
    apply hilbertDouble_ext <;> simp only [blockOperator_fst, blockOperator_snd,
      zero_apply, zero_add, hilbertSecondInclusion_fst,
      hilbertSecondInclusion_snd]
  rw [he, norm_hilbertSecondInclusion]
  exact (ContinuousLinearMap.le_opNorm A v.snd).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le H v) (norm_nonneg _))

theorem blockDiagonal_norm_le (A D : H →L[ℂ] H) :
    ‖blockOperator A 0 0 D‖ ≤ ‖A‖ + ‖D‖ := by
  have he : blockOperator A 0 0 D = blockOperator A 0 0 0 + blockOperator 0 0 0 D := by
    rw [blockOperator_add]
    simp only [zero_add, add_zero]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (blockFirst_norm_le A) (blockSecond_norm_le D))

theorem blockDiagonalHom_continuous : Continuous (blockDiagonalHom (H := H)) := by
  let L := (blockDiagonalHom (H := H)).toLinearMap.mkContinuous 2 (fun p => by
    change ‖blockOperator p.1 0 0 p.2‖ ≤ 2 * ‖p‖
    apply (blockDiagonal_norm_le _ _).trans
    have hf := norm_fst_le p
    have hs := norm_snd_le p
    linarith only [hf, hs])
  exact L.continuous

theorem blockDiagonal_cfc (A D : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hD : IsSelfAdjoint D) (f : ℂ → ℂ) (hf : Continuous f) :
    cfc f (blockOperator A 0 0 D) = blockOperator (cfc f A) 0 0 (cfc f D) := by
  have hAD : IsStarNormal (A, D) := by
    constructor
    change (A.adjoint * A, D.adjoint * D) = (A * A.adjoint, D * D.adjoint)
    rw [hA.adjoint_eq, hD.adjoint_eq]
  have hB : IsStarNormal (blockOperator A 0 0 D) :=
    (blockDiagonal_selfAdjoint hA hD).isStarNormal
  change cfc f (blockDiagonalHom (A, D)) = _
  rw [← blockDiagonalHom.map_cfc f (A, D) hf.continuousOn
    blockDiagonalHom_continuous hAD hB]
  rw [cfc_map_prod (S := ℂ) f A D hf.continuousOn hAD hA.isStarNormal hD.isStarNormal]
  rfl

open MeasureTheory
open NeumannProduct (Point)

variable {d : ℕ}

theorem shellBlockFree_cfc {g : ℝ → ℂ} (hg : Continuous g)
    (hg₀ : g 0 = 0) (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    cfc (fun z : ℂ => g z.re) (shellBlockFree (d := d) h hk t) =
      blockOperator ((shellTestSymbol g hg.measurable b hgb h hk t).operator volume) 0 0 0 := by
  rw [shellBlockFree, blockDiagonal_cfc _ _ (edgeShellMultiplier_selfAdjoint h hk t .numerator)
    (IsSelfAdjoint.zero _) (fun z : ℂ => g z.re) (hg.comp Complex.continuous_re),
    shellTestSymbol_cfc hg b hgb, cfc_apply_zero]
  simp only [Complex.zero_re, hg₀, map_zero]

end HighDimensionalNeumannPolya
