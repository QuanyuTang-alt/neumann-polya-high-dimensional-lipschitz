module

public import HighDimensionalNeumannPolya.HilbertBlock
public import HighDimensionalNeumannPolya.WholeSpaceSelfAdjoint
public import HighDimensionalNeumannPolya.WholeSpaceRegularization

/-!
The manuscript's actual Hilbert-space blocks `U`, `J`, `H`, `G`, `E`.
The switch is a self-adjoint unitary, and the perturbation has the
exact commutator decomposition used in the relative trace expansion.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

abbrev FreeDouble (d : ℕ) := HilbertDouble (FreeL2 d)

def positionSwitch (Ω : Opens (Point d)) : FreeDouble d →L[ℂ] FreeDouble d :=
  blockOperator (positionProjection Ω) (positionComplement Ω)
    (positionComplement Ω) (positionProjection Ω)

def positionBlockProjection (Ω : Opens (Point d)) : FreeDouble d →L[ℂ] FreeDouble d :=
  blockOperator (positionProjection Ω) 0 0 (positionComplement Ω)

def firstBlockProjection : FreeDouble d →L[ℂ] FreeDouble d :=
  blockOperator 1 0 0 0

def shellBlockFree {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeDouble d →L[ℂ] FreeDouble d :=
  blockOperator (edgeShellMultiplier h hk t .numerator) 0 0 0

def shellBlockMultiplier {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeDouble d →L[ℂ] FreeDouble d :=
  blockOperator (edgeShellMultiplier h hk t .numerator) 0 0
    (edgeShellMultiplier h hk t .numerator)

def shellBlockNumerator (Ω : Opens (Point d)) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeDouble d →L[ℂ] FreeDouble d :=
  positionSwitch Ω *
    blockOperator (wholeSpaceNumerator Ω .inside h hk t) 0 0
      (wholeSpaceNumerator Ω .outside h hk t) * positionSwitch Ω

def shellBlockPerturbation (Ω : Opens (Point d)) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeDouble d →L[ℂ] FreeDouble d :=
  shellBlockNumerator Ω h hk t - shellBlockFree h hk t

theorem positionProjection_add_complement (Ω : Opens (Point d)) :
    positionProjection Ω + positionComplement Ω = 1 := by
  change positionProjection Ω + (1 - positionProjection Ω) = 1
  abel

theorem positionSwitch_selfAdjoint (Ω : Opens (Point d)) :
    IsSelfAdjoint (positionSwitch Ω) := by
  change IsSelfAdjoint (blockOperator (positionProjection Ω) (positionComplement Ω)
    (positionComplement Ω) (positionProjection Ω))
  simpa only [(positionComplement_selfAdjoint Ω).adjoint_eq] using
    blockOperator_selfAdjoint (B := positionComplement Ω)
      (positionProjection_selfAdjoint Ω) (positionProjection_selfAdjoint Ω)

theorem positionSwitch_involution (Ω : Opens (Point d)) :
    positionSwitch Ω * positionSwitch Ω = 1 := by
  rw [positionSwitch, blockOperator_mul]
  simp only [positionProjection_idempotent, positionComplement_idempotent,
    positionProjection_mul_complement, positionComplement_mul_projection,
    positionProjection_add_complement, add_zero]
  rw [add_comm (positionComplement Ω), positionProjection_add_complement, blockOperator_one]

theorem norm_positionSwitch (Ω : Opens (Point d)) (v : FreeDouble d) :
    ‖positionSwitch Ω v‖ = ‖v‖ := by
  have hi := (positionSwitch_selfAdjoint Ω).isSymmetric v (positionSwitch Ω v)
  have he := congrArg (fun A : FreeDouble d →L[ℂ] FreeDouble d => A v)
    (positionSwitch_involution Ω)
  change positionSwitch Ω (positionSwitch Ω v) = v at he
  change ⟪positionSwitch Ω v, positionSwitch Ω v⟫_ℂ =
    ⟪v, positionSwitch Ω (positionSwitch Ω v)⟫_ℂ at hi
  rw [he] at hi
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (positionSwitch Ω v)).trans
    ((congrArg Complex.re hi).trans (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v).symm)

theorem positionBlockProjection_selfAdjoint (Ω : Opens (Point d)) :
    IsSelfAdjoint (positionBlockProjection Ω) :=
  blockDiagonal_selfAdjoint (positionProjection_selfAdjoint Ω)
    (positionComplement_selfAdjoint Ω)

theorem positionBlockProjection_idempotent (Ω : Opens (Point d)) :
    positionBlockProjection Ω * positionBlockProjection Ω = positionBlockProjection Ω := by
  rw [positionBlockProjection, blockOperator_mul]
  simp only [mul_zero, zero_mul, add_zero, zero_add,
    positionProjection_idempotent, positionComplement_idempotent]

theorem norm_positionBlockProjection_le (Ω : Opens (Point d)) (v : FreeDouble d) :
    ‖positionBlockProjection Ω v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖positionProjection Ω v.fst + 0‖ ^ 2 +
    ‖0 + positionComplement Ω v.snd‖ ^ 2 ≤ ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2
  rw [add_zero, zero_add]
  exact add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (norm_positionProjection_apply_le Ω v.fst) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_positionComplement_apply_le Ω v.snd) 2)

theorem positionSwitch_projection_conjugate (Ω : Opens (Point d)) :
    positionSwitch Ω * positionBlockProjection Ω * positionSwitch Ω = firstBlockProjection := by
  rw [positionSwitch, positionBlockProjection, blockOperator_mul, blockOperator_mul]
  simp only [mul_zero, zero_mul, add_zero, zero_add,
    positionProjection_idempotent, positionComplement_idempotent,
    positionProjection_mul_complement, positionComplement_mul_projection,
    positionProjection_add_complement, firstBlockProjection]

theorem shellBlockFree_selfAdjoint {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    IsSelfAdjoint (shellBlockFree (d := d) h hk t) :=
  blockDiagonal_selfAdjoint (edgeShellMultiplier_selfAdjoint h hk t .numerator)
    (IsSelfAdjoint.zero _)

theorem shellBlockNumerator_selfAdjoint (Ω : Opens (Point d)) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    IsSelfAdjoint (shellBlockNumerator Ω h hk t) :=
  (blockDiagonal_selfAdjoint (wholeSpaceNumerator_selfAdjoint Ω .inside h hk t)
    (wholeSpaceNumerator_selfAdjoint Ω .outside h hk t)).conjugate_self
      (positionSwitch_selfAdjoint Ω)

theorem shellBlockPerturbation_selfAdjoint (Ω : Opens (Point d)) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    IsSelfAdjoint (shellBlockPerturbation Ω h hk t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', shellBlockPerturbation, map_sub,
    (shellBlockNumerator_selfAdjoint Ω h hk t).adjoint_eq,
    (shellBlockFree_selfAdjoint (d := d) h hk t).adjoint_eq]

theorem shellBlockMultiplier_firstBlock {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    shellBlockMultiplier (d := d) h hk t * firstBlockProjection = shellBlockFree h hk t := by
  rw [shellBlockMultiplier, firstBlockProjection, blockOperator_mul]
  simp only [mul_one, mul_zero, add_zero, shellBlockFree]

theorem shellBlockNumerator_diagonal (Ω : Opens (Point d)) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    blockOperator (wholeSpaceNumerator Ω .inside h hk t) 0 0
        (wholeSpaceNumerator Ω .outside h hk t) =
      shellBlockMultiplier h hk t * positionBlockProjection Ω +
        blockOperator (wholeSpacePerturbation Ω .inside h hk t) 0 0
          (wholeSpacePerturbation Ω .outside h hk t) := by
  rw [shellBlockMultiplier, positionBlockProjection, blockOperator_mul, blockOperator_add]
  simp only [mul_zero, zero_mul, add_zero, zero_add, wholeSpacePerturbation,
    channelProjection]
  congr 1 <;> abel

theorem blockPerturbation_algebra {A : Type*} [Ring A] (U M J D H : A)
    (h : M * U * J * U = H) :
    U * (M * J + D) * U - H =
      (U * M - M * U) * J * U + U * D * U := by
  simp only [mul_add, add_mul, sub_mul, mul_assoc] at h ⊢
  rw [h]
  abel

theorem shellBlockPerturbation_decomposition (Ω : Opens (Point d)) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    shellBlockPerturbation Ω h hk t =
      (positionSwitch Ω * shellBlockMultiplier h hk t -
        shellBlockMultiplier h hk t * positionSwitch Ω) *
          positionBlockProjection Ω * positionSwitch Ω +
      positionSwitch Ω *
        blockOperator (wholeSpacePerturbation Ω .inside h hk t) 0 0
          (wholeSpacePerturbation Ω .outside h hk t) * positionSwitch Ω := by
  rw [shellBlockPerturbation, shellBlockNumerator, shellBlockNumerator_diagonal]
  have he : shellBlockMultiplier (d := d) h hk t * positionSwitch Ω *
      positionBlockProjection Ω * positionSwitch Ω = shellBlockFree (d := d) h hk t := by
    calc
      _ = shellBlockMultiplier (d := d) h hk t *
          (positionSwitch Ω * positionBlockProjection Ω * positionSwitch Ω) := by
        simp only [mul_assoc]
      _ = shellBlockMultiplier (d := d) h hk t * firstBlockProjection :=
        congrArg (fun A : FreeDouble d →L[ℂ] FreeDouble d =>
          shellBlockMultiplier (d := d) h hk t * A) (positionSwitch_projection_conjugate Ω)
      _ = shellBlockFree (d := d) h hk t := shellBlockMultiplier_firstBlock (d := d) h hk t
  exact blockPerturbation_algebra (positionSwitch Ω) (shellBlockMultiplier (d := d) h hk t)
    (positionBlockProjection Ω)
    (blockOperator (wholeSpacePerturbation Ω .inside h hk t) 0 0
      (wholeSpacePerturbation Ω .outside h hk t)) (shellBlockFree (d := d) h hk t) he

end HighDimensionalNeumannPolya
