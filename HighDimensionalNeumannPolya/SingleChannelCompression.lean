module

public import HighDimensionalNeumannPolya.ConjugateFunctionalCalculus
public import HighDimensionalNeumannPolya.WholeNumeratorIndex

/-!
Exact reduction of the actual compressed functional calculus to the
single inside channel, before taking traces.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

theorem involution_projection_sandwich {A : Type*} [Ring A] (U J F T : A)
    (hUU : U * U = 1) (hF : U * J * U = F) :
    J * (U * T * U) * J = U * (F * T * F) * U := by
  have hJU : J * U = U * F := by
    rw [← hF]
    calc
      J * U = (U * U) * J * U := by rw [hUU, one_mul]
      _ = U * (U * J * U) := by noncomm_ring
  have hUJ : U * J = F * U := by
    rw [← hF]
    calc
      U * J = U * J * (U * U) := by rw [hUU, mul_one]
      _ = U * J * U * U := by noncomm_ring
  calc
    J * (U * T * U) * J = (J * U) * T * (U * J) := by noncomm_ring
    _ = (U * F) * T * (F * U) := by rw [hJU, hUJ]
    _ = U * (F * T * F) * U := by noncomm_ring

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem firstBlockProjection_sandwich (A D : FreeL2 d →L[ℂ] FreeL2 d) :
    firstBlockProjection * blockOperator A 0 0 D * firstBlockProjection =
      blockOperator A 0 0 0 := by
  rw [firstBlockProjection, blockOperator_mul, blockOperator_mul]
  simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero]

theorem positionSwitch_compressed_diagonal (Ω : Opens (Point d))
    (A D : FreeL2 d →L[ℂ] FreeL2 d) :
    positionBlockProjection Ω *
      (positionSwitch Ω * blockOperator A 0 0 D * positionSwitch Ω) *
        positionBlockProjection Ω =
      positionSwitch Ω * blockOperator A 0 0 0 * positionSwitch Ω :=
  (involution_projection_sandwich (positionSwitch Ω) (positionBlockProjection Ω)
    firstBlockProjection (blockOperator A 0 0 D) (positionSwitch_involution Ω)
      (positionSwitch_projection_conjugate Ω)).trans
    (congrArg (fun B : FreeDouble d →L[ℂ] FreeDouble d =>
      positionSwitch Ω * B * positionSwitch Ω) (firstBlockProjection_sandwich A D))

theorem shellBlockNumerator_compressed_cfc (Ω : Opens (Point d))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ)
    (f : ℂ → ℂ) (hf : Continuous f) :
    positionBlockProjection Ω * cfc f (shellBlockNumerator Ω h hk t) *
      positionBlockProjection Ω =
        positionSwitch Ω * blockOperator (cfc f (wholeSpaceNumerator Ω .inside h hk t)) 0 0 0 *
          positionSwitch Ω :=
  (congrArg (fun B : FreeDouble d →L[ℂ] FreeDouble d =>
    positionBlockProjection Ω * B * positionBlockProjection Ω)
      (shellBlockNumerator_cfc Ω h hk t f hf)).trans
    (positionSwitch_compressed_diagonal Ω (cfc f (wholeSpaceNumerator Ω .inside h hk t))
      (cfc f (wholeSpaceNumerator Ω .outside h hk t)))

end HighDimensionalNeumannPolya
