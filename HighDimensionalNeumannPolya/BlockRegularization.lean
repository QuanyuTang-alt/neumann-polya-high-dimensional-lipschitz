module

public import HighDimensionalNeumannPolya.BlockHeat

/-!
Uniform relative squared-HS continuity for the complete Hilbert block
perturbation and projection commutator at the square-root edge.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem signedCommutatorBlock_sub (A B : FreeL2 d →L[ℂ] FreeL2 d) :
    signedCommutatorBlock A - signedCommutatorBlock B = signedCommutatorBlock (A - B) := by
  rw [signedCommutatorBlock, signedCommutatorBlock, blockOperator_sub]
  change blockOperator (-A - -B) (A - B) (A - B) (-A - -B) =
    blockOperator (-(A - B)) (A - B) (A - B) (-(A - B))
  congr 1 <;> abel

theorem blockConjugate_difference {A : Type*} [Ring A] (U J C D C' D' : A) :
    (C * J * U + U * D * U) - (C' * J * U + U * D' * U) =
      (C - C') * J * U + U * (D - D') * U := by
  simp only [sub_mul, mul_sub]
  abel

set_option maxHeartbeats 600000 in
theorem shellBlockPerturbation_difference_hilbertSchmidtSq_le (Ω : Opens (Point d))
    {k k' : ℝ → ℝ} {C C' : ℝ}
    (h : HasEdgeBounds k C 0) (h' : HasEdgeBounds k' C' 0)
    (hk : Measurable k) (hk' : Measurable k') (t : ℝ) :
    hilbertSchmidtSq (shellBlockPerturbation Ω h hk t -
      shellBlockPerturbation Ω h' hk' t) ≤
        32 * hilbertSchmidtSq (shellNumeratorCommutator Ω h hk t -
          shellNumeratorCommutator Ω h' hk' t) +
        8 * (hilbertSchmidtSq (wholeSpacePerturbation Ω .inside h hk t -
          wholeSpacePerturbation Ω .inside h' hk' t) +
        hilbertSchmidtSq (wholeSpacePerturbation Ω .outside h hk t -
          wholeSpacePerturbation Ω .outside h' hk' t)) := by
  rw [shellBlockPerturbation_decomposition, shellBlockPerturbation_decomposition,
    shellSwitchCommutator_eq, shellSwitchCommutator_eq, blockConjugate_difference,
    signedCommutatorBlock_sub, blockDiagonal_sub]
  let A : FreeL2 d →L[ℂ] FreeL2 d :=
    shellNumeratorCommutator Ω h hk t - shellNumeratorCommutator Ω h' hk' t
  let P : FreeL2 d →L[ℂ] FreeL2 d :=
    wholeSpacePerturbation Ω .inside h hk t - wholeSpacePerturbation Ω .inside h' hk' t
  let Q : FreeL2 d →L[ℂ] FreeL2 d :=
    wholeSpacePerturbation Ω .outside h hk t - wholeSpacePerturbation Ω .outside h' hk' t
  exact signedBlockPerturbation_hilbertSchmidtSq_le Ω A P Q

theorem shellNumeratorCommutator_difference_uniform_convergence :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          hilbertSchmidtSq
            (shellNumeratorCommutator Ω (regularizedRoot_edgeBounds ha)
              (FrozenTrial.cutoffRoot_continuous a).measurable t -
            shellNumeratorCommutator Ω sharpRoot_edgeBounds
              Real.continuous_sqrt.measurable t) ≤
            ENNReal.ofReal (ε * relativeHeatMass Ω hfinite) := by
  intro ε hε
  obtain ⟨δ, hδ, hconv⟩ := profileCommutator_difference_uniform_convergence .numerator ε hε
  refine ⟨δ, hδ, ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  change hilbertSchmidtSq (regularizedProfileCommutator Ω a ha .numerator t -
    sharpProfileCommutator Ω .numerator t) ≤ _
  convert hconv d hd Ω hfinite hpos t ht ht1 a ha haδ using 1
  dsimp only [relativeHeatMass]
  congr 1
  ring

theorem shellBlockPerturbation_difference_uniform_convergence :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          hilbertSchmidtSq
            (shellBlockPerturbation Ω (regularizedRoot_edgeBounds ha)
              (FrozenTrial.cutoffRoot_continuous a).measurable t -
            shellBlockPerturbation Ω sharpRoot_edgeBounds
              Real.continuous_sqrt.measurable t) ≤
            ENNReal.ofReal (ε * relativeHeatMass Ω hfinite) := by
  intro ε hε
  have hη : 0 < ε / 48 := by positivity
  obtain ⟨δ₁, hδ₁, hconv₁⟩ :=
    shellNumeratorCommutator_difference_uniform_convergence (ε / 48) hη
  obtain ⟨δ₂, hδ₂, hconv₂⟩ :=
    wholeSpacePerturbation_difference_uniform_convergence .inside (ε / 48) hη
  obtain ⟨δ₃, hδ₃, hconv₃⟩ :=
    wholeSpacePerturbation_difference_uniform_convergence .outside (ε / 48) hη
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have ha₁ := (lt_min_iff.mp haδ).1
  have ha₂ := (lt_min_iff.mp (lt_min_iff.mp haδ).2).1
  have ha₃ := (lt_min_iff.mp (lt_min_iff.mp haδ).2).2
  have hA := hconv₁ d hd Ω hfinite hpos t ht ht1 a ha ha₁
  have hP := hconv₂ d hd Ω hfinite hpos t ht ht1 a ha ha₂
  have hQ := hconv₃ d hd Ω hfinite hpos t ht ht1 a ha ha₃
  let e := (ε / 48) * relativeHeatMass Ω hfinite
  have he : 0 ≤ e := mul_nonneg hη.le (relativeHeatMass_nonneg Ω hfinite hpos hd)
  apply (shellBlockPerturbation_difference_hilbertSchmidtSq_le Ω
    (regularizedRoot_edgeBounds ha) sharpRoot_edgeBounds
    (FrozenTrial.cutoffRoot_continuous a).measurable Real.continuous_sqrt.measurable t).trans
  apply (add_le_add (mul_le_mul_right hA 32)
    (mul_le_mul_right (add_le_add hP hQ) 8)).trans_eq
  change 32 * ENNReal.ofReal e + 8 * (ENNReal.ofReal e + ENNReal.ofReal e) = _
  rw [show (32 : ℝ≥0∞) = ENNReal.ofReal (32 : ℝ) by norm_num,
    show (8 : ℝ≥0∞) = ENNReal.ofReal (8 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32),
    ← ENNReal.ofReal_add he he,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [e]
  ring

theorem shellProjectionFreeCommutator_difference_uniform_convergence :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          hilbertSchmidtSq
            ((positionBlockProjection Ω *
              shellBlockFree (regularizedRoot_edgeBounds ha)
                (FrozenTrial.cutoffRoot_continuous a).measurable t -
              shellBlockFree (regularizedRoot_edgeBounds ha)
                (FrozenTrial.cutoffRoot_continuous a).measurable t *
                  positionBlockProjection Ω) -
            (positionBlockProjection Ω *
              shellBlockFree sharpRoot_edgeBounds Real.continuous_sqrt.measurable t -
              shellBlockFree sharpRoot_edgeBounds Real.continuous_sqrt.measurable t *
                positionBlockProjection Ω)) ≤
            ENNReal.ofReal (ε * relativeHeatMass Ω hfinite) := by
  intro ε hε
  obtain ⟨δ, hδ, hconv⟩ := shellNumeratorCommutator_difference_uniform_convergence
    (ε / 4) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  rw [shellProjectionFreeCommutator_eq, shellProjectionFreeCommutator_eq,
    blockDiagonal_sub]
  rw [show (0 : FreeL2 d →L[ℂ] FreeL2 d) - 0 = 0 from sub_self _]
  rw [show -shellNumeratorCommutator Ω (regularizedRoot_edgeBounds ha)
      (FrozenTrial.cutoffRoot_continuous a).measurable t -
      -shellNumeratorCommutator Ω sharpRoot_edgeBounds Real.continuous_sqrt.measurable t =
    -(shellNumeratorCommutator Ω (regularizedRoot_edgeBounds ha)
      (FrozenTrial.cutoffRoot_continuous a).measurable t -
      shellNumeratorCommutator Ω sharpRoot_edgeBounds Real.continuous_sqrt.measurable t)
        by abel]
  apply (firstCommutatorBlock_hilbertSchmidtSq_le _).trans
  apply (mul_le_mul_right (hconv d hd Ω hfinite hpos t ht ht1 a ha haδ) 4).trans_eq
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  ring

end HighDimensionalNeumannPolya
