module

public import HighDimensionalNeumannPolya.BlockFunctionalCalculus
public import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
Continuous functional calculus respects the manuscript's actual
self-adjoint unitary switch.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem selfAdjointInvolution_cfc (U A : H →L[ℂ] H)
    (hU : IsSelfAdjoint U) (hUU : U * U = 1) (hA : IsSelfAdjoint A)
    (f : ℂ → ℂ) (hf : Continuous f) :
    cfc f (U * A * U) = U * cfc f A * U := by
  let u : unitary (H →L[ℂ] H) := ⟨U, by
    rw [Unitary.mem_iff, hU.star_eq]
    exact ⟨hUU, hUU⟩⟩
  let Φ := (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) u).toStarAlgHom
  have hΦ : Continuous Φ := by
    change Continuous (fun B : H →L[ℂ] H => U * B * star U)
    fun_prop
  have hΦA : IsStarNormal (Φ A) := by
    change IsStarNormal (U * A * star U)
    rw [hU.star_eq]
    exact (hA.conjugate_self hU).isStarNormal
  have hc := Φ.map_cfc f A hf.continuousOn hΦ hA.isStarNormal hΦA
  change U * cfc f A * star U = cfc f (U * A * star U) at hc
  rw [hU.star_eq] at hc
  exact hc.symm

open MeasureTheory Set TopologicalSpace
open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem shellBlockNumerator_cfc (Ω : Opens (Point d))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ)
    (f : ℂ → ℂ) (hf : Continuous f) :
    cfc f (shellBlockNumerator Ω h hk t) =
      positionSwitch Ω *
        blockOperator (cfc f (wholeSpaceNumerator Ω .inside h hk t)) 0 0
          (cfc f (wholeSpaceNumerator Ω .outside h hk t)) * positionSwitch Ω := by
  have hconj := selfAdjointInvolution_cfc (positionSwitch Ω)
    (blockOperator (wholeSpaceNumerator Ω .inside h hk t) 0 0
      (wholeSpaceNumerator Ω .outside h hk t))
    (positionSwitch_selfAdjoint Ω) (positionSwitch_involution Ω)
    (blockDiagonal_selfAdjoint (wholeSpaceNumerator_selfAdjoint Ω .inside h hk t)
      (wholeSpaceNumerator_selfAdjoint Ω .outside h hk t)) f hf
  have hdiag := blockDiagonal_cfc (wholeSpaceNumerator Ω .inside h hk t)
    (wholeSpaceNumerator Ω .outside h hk t) (wholeSpaceNumerator_selfAdjoint Ω .inside h hk t)
      (wholeSpaceNumerator_selfAdjoint Ω .outside h hk t) f hf
  exact hconj.trans (congrArg
    (fun B : FreeDouble d →L[ℂ] FreeDouble d => positionSwitch Ω * B * positionSwitch Ω) hdiag)

end HighDimensionalNeumannPolya
