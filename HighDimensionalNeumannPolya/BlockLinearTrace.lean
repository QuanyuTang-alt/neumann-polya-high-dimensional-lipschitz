module

public import HighDimensionalNeumannPolya.BlockFunctionalCalculus

/-!
The exact compressed linear term of the manuscript blocks, including
its off-diagonal entry. The trace keeps the inside perturbation term
minus `P F Q m P`; the off-diagonal entry vanishes only after taking trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal

namespace HighDimensionalNeumannPolya

theorem projection_linear_decomposition {A : Type*} [Ring A]
    (P F T M : A) (hP : P * P = P) :
    P * F * P * T * P - P * F * M * P =
      P * F * P * (T - M * P) * P - P * F * (1 - P) * M * P := by
  noncomm_ring
  simp only [hP]
  abel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
theorem blockFirst_eq_compositions (A : H →L[ℂ] H) :
    blockOperator A 0 0 0 =
      hilbertFirstInclusion.comp (A.comp (WithLp.fstL 2 ℂ H H)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply hilbertDouble_ext <;> simp only [blockOperator_fst, blockOperator_snd,
    zero_apply, add_zero, ContinuousLinearMap.comp_apply,
    hilbertFirstInclusion_fst, hilbertFirstInclusion_snd]
  rfl

theorem blockFirst_isTraceClass {A : H →L[ℂ] H} (hA : IsTraceClass A) :
    IsTraceClass (blockOperator A 0 0 0) := by
  rw [blockFirst_eq_compositions]
  exact (hA.comp_right (WithLp.fstL 2 ℂ H H)).comp_left hilbertFirstInclusion

theorem blockFirst_trace {A : H →L[ℂ] H} (hA : IsTraceClass A) :
    operatorTrace (blockOperator A 0 0 0) = operatorTrace A := by
  rw [blockFirst_eq_compositions,
    operatorTrace_cyclic (hA.comp_right (WithLp.fstL 2 ℂ H H)) hilbertFirstInclusion]
  have he : (A.comp (WithLp.fstL 2 ℂ H H)).comp hilbertFirstInclusion = A := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [he]

theorem blockUpper_trace (A B : H →L[ℂ] H)
    (hT : IsTraceClass (blockOperator A B 0 0)) :
    operatorTrace (blockOperator A B 0 0) = operatorTrace A := by
  let R := (WithLp.fstL 2 ℂ H H).comp (blockOperator A B 0 0)
  have hR : IsTraceClass R := hT.comp_left (WithLp.fstL 2 ℂ H H)
  have he : blockOperator A B 0 0 = hilbertFirstInclusion.comp R := by
    apply ContinuousLinearMap.ext
    intro v
    apply hilbertDouble_ext <;> simp only [R, ContinuousLinearMap.comp_apply,
      hilbertFirstInclusion_fst, hilbertFirstInclusion_snd, blockOperator_fst,
      blockOperator_snd, zero_apply, add_zero]
    rfl
  have he' : R.comp hilbertFirstInclusion = A := by
    apply ContinuousLinearMap.ext
    intro v
    change A v + B 0 = A v
    rw [map_zero, add_zero]
  rw [he, operatorTrace_cyclic hR hilbertFirstInclusion, he']

theorem blockUpper_first_isTraceClass (A B : H →L[ℂ] H)
    (hT : IsTraceClass (blockOperator A B 0 0)) : IsTraceClass A := by
  have he : ((WithLp.fstL 2 ℂ H H).comp (blockOperator A B 0 0)).comp
      hilbertFirstInclusion = A := by
    apply ContinuousLinearMap.ext
    intro v
    change A v + B 0 = A v
    rw [map_zero, add_zero]
  rw [← he]
  exact (hT.comp_left (WithLp.fstL 2 ℂ H H)).comp_right hilbertFirstInclusion

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem shellBlockLinear_compressed_operator (Ω : Opens (Point d))
    {g : ℝ → ℂ} (hg : Continuous g) (hg₀ : g 0 = 0)
    (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    let P := positionProjection Ω
    let F := (shellTestSymbol g hg.measurable b hgb h hk t).operator volume
    let J := positionBlockProjection Ω
    J * cfc (fun z : ℂ => g z.re) (shellBlockFree h hk t) *
        shellBlockPerturbation Ω h hk t * J =
      blockOperator (P * F * P * wholeSpacePerturbation Ω .inside h hk t * P -
        shellCrossLinearTerm Ω g hg.measurable b hgb h hk t)
        (P * F * P * wholeSpaceNumerator Ω .inside h hk t * positionComplement Ω) 0 0 := by
  dsimp only
  rw [shellBlockFree_cfc hg hg₀ b hgb]
  let P := positionProjection Ω
  let Q := positionComplement Ω
  let F := (shellTestSymbol (d := d) g hg.measurable b hgb h hk t).operator volume
  let M := edgeShellMultiplier (d := d) h hk t .numerator
  let T := wholeSpaceNumerator Ω .inside h hk t
  let T' := wholeSpaceNumerator Ω .outside h hk t
  have hQP : Q * P = 0 := positionComplement_mul_projection Ω
  have hPQ : P * Q = 0 := positionProjection_mul_complement Ω
  have hPP : P * P = P := positionProjection_idempotent Ω
  have hQQ : Q * Q = Q := positionComplement_idempotent Ω
  change blockOperator P 0 0 Q * blockOperator F 0 0 0 *
      (blockOperator P Q Q P * blockOperator T 0 0 T' *
        blockOperator P Q Q P - blockOperator M 0 0 0) *
          blockOperator P 0 0 Q = _
  simp only [blockOperator_mul, blockOperator_sub, mul_zero, zero_mul, add_zero, zero_add]
  have he : P * F * (P * T * P + Q * T' * Q - M) * P =
      P * F * P * T * P - P * F * M * P := by
    simp only [mul_sub, mul_add, sub_mul, add_mul, mul_assoc, hQP, hPP, mul_zero, add_zero]
  have ho : P * F * (P * T * Q + Q * T' * P - 0) * Q = P * F * P * T * Q := by
    simp only [sub_zero, mul_add, add_mul, mul_assoc, hPQ, hQQ, mul_zero, add_zero]
  conv_lhs => rw [he, ho]
  conv_lhs => rw [projection_linear_decomposition P F T M hPP]
  rfl

theorem shellBlockLinear_compressed_trace (Ω : Opens (Point d))
    {g : ℝ → ℂ} (hg : Continuous g) (hg₀ : g 0 = 0)
    (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ)
    (hinside : IsTraceClass (positionProjection Ω *
      (shellTestSymbol g hg.measurable b hgb h hk t).operator volume *
        positionProjection Ω * wholeSpacePerturbation Ω .inside h hk t * positionProjection Ω))
    (hcross : IsTraceClass (shellCrossLinearTerm Ω g hg.measurable b hgb h hk t))
    (hlinear : IsTraceClass (positionBlockProjection Ω *
      cfc (fun z : ℂ => g z.re) (shellBlockFree h hk t) *
        shellBlockPerturbation Ω h hk t * positionBlockProjection Ω)) :
    let P := positionProjection Ω
    let F := (shellTestSymbol g hg.measurable b hgb h hk t).operator volume
    let J := positionBlockProjection Ω
    operatorTrace (J * cfc (fun z : ℂ => g z.re) (shellBlockFree h hk t) *
        shellBlockPerturbation Ω h hk t * J) =
      operatorTrace (P * F * P * wholeSpacePerturbation Ω .inside h hk t * P) -
        operatorTrace (shellCrossLinearTerm Ω g hg.measurable b hgb h hk t) := by
  dsimp only
  rw [shellBlockLinear_compressed_operator Ω hg hg₀ b hgb h hk t] at hlinear ⊢
  rw [blockUpper_trace _ _ hlinear]
  let A : TraceOperator (FreeL2 d) (FreeL2 d) := ⟨_, hinside⟩
  let B : TraceOperator (FreeL2 d) (FreeL2 d) := ⟨_, hcross⟩
  exact (TraceOperator.trace.map_sub A B)

end HighDimensionalNeumannPolya
