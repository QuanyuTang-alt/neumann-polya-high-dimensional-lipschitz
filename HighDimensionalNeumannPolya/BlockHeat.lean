module

public import HighDimensionalNeumannPolya.WholeSpaceBlock

/-!
Dimension-independent relative heat bounds for the actual block
perturbation and the commutator of the block projection with the
free multiplier. The bounds use the intrinsic squared HS norm.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def shellNumeratorCommutator (Ω : Opens (Point d)) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  edgeShellMultiplier h hk t .numerator * positionProjection Ω -
    positionProjection Ω * edgeShellMultiplier h hk t .numerator

def signedCommutatorBlock (A : FreeL2 d →L[ℂ] FreeL2 d) :
    FreeDouble d →L[ℂ] FreeDouble d :=
  blockOperator (-A) A A (-A)

theorem shellSwitchCommutator_eq (Ω : Opens (Point d)) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    positionSwitch Ω * shellBlockMultiplier h hk t -
        shellBlockMultiplier h hk t * positionSwitch Ω =
      signedCommutatorBlock (shellNumeratorCommutator Ω h hk t) := by
  rw [positionSwitch, shellBlockMultiplier, blockOperator_mul, blockOperator_mul,
    blockOperator_sub, signedCommutatorBlock]
  simp only [mul_zero, zero_mul, add_zero, zero_add, shellNumeratorCommutator,
    positionComplement, mul_sub, sub_mul,
    show ContinuousLinearMap.id ℂ (FreeL2 d) = (1 : FreeL2 d →L[ℂ] FreeL2 d) from rfl,
    mul_one, one_mul]
  congr 1 <;> abel

theorem shellProjectionFreeCommutator_eq (Ω : Opens (Point d)) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    positionBlockProjection Ω * shellBlockFree h hk t -
        shellBlockFree h hk t * positionBlockProjection Ω =
      blockOperator (-shellNumeratorCommutator Ω h hk t) 0 0 0 := by
  rw [positionBlockProjection, shellBlockFree, blockOperator_mul, blockOperator_mul,
    blockOperator_sub]
  simp only [mul_zero, zero_mul, add_zero, sub_self,
    shellNumeratorCommutator]
  congr 1
  abel

theorem signedCommutatorBlock_hilbertSchmidtSq_le (A : FreeL2 d →L[ℂ] FreeL2 d) :
    hilbertSchmidtSq (signedCommutatorBlock A) ≤ 16 * hilbertSchmidtSq A := by
  apply (blockOperator_hilbertSchmidtSq_le (-A) A A (-A)).trans_eq
  rw [hilbertSchmidtSq_neg]
  ring

theorem firstCommutatorBlock_hilbertSchmidtSq_le (A : FreeL2 d →L[ℂ] FreeL2 d) :
    hilbertSchmidtSq (blockOperator (-A) 0 0 0) ≤ 4 * hilbertSchmidtSq A := by
  simpa only [hilbertSchmidtSq_neg, hilbertSchmidtSq_zero, add_zero] using
    blockOperator_hilbertSchmidtSq_le (-A) 0 0 0

theorem diagonalBlock_hilbertSchmidtSq_le (A B : FreeL2 d →L[ℂ] FreeL2 d) :
    hilbertSchmidtSq (blockOperator A 0 0 B) ≤
      4 * (hilbertSchmidtSq A + hilbertSchmidtSq B) := by
  simpa only [hilbertSchmidtSq_zero, add_zero] using
    blockOperator_hilbertSchmidtSq_le A 0 0 B

theorem hilbertSchmidtSq_switch_conjugate_le (Ω : Opens (Point d))
    (A : FreeDouble d →L[ℂ] FreeDouble d) :
    hilbertSchmidtSq (positionSwitch Ω * A * positionSwitch Ω) ≤ hilbertSchmidtSq A := by
  apply (hilbertSchmidtSq_comp_right_contraction
    (H := FreeDouble d) (K := FreeDouble d) (L := FreeDouble d)
    (positionSwitch Ω * A) (positionSwitch Ω) (fun v => (norm_positionSwitch Ω v).le)).trans
  exact hilbertSchmidtSq_mono (fun v => (norm_positionSwitch Ω (A v)).le)

theorem hilbertSchmidtSq_projection_switch_right_le (Ω : Opens (Point d))
    (A : FreeDouble d →L[ℂ] FreeDouble d) :
    hilbertSchmidtSq (A * positionBlockProjection Ω * positionSwitch Ω) ≤
      hilbertSchmidtSq A := by
  apply (hilbertSchmidtSq_comp_right_contraction
    (H := FreeDouble d) (K := FreeDouble d) (L := FreeDouble d)
    (A * positionBlockProjection Ω) (positionSwitch Ω)
      (fun v => (norm_positionSwitch Ω v).le)).trans
  exact hilbertSchmidtSq_comp_right_contraction
    (H := FreeDouble d) (K := FreeDouble d) (L := FreeDouble d)
    A (positionBlockProjection Ω) (norm_positionBlockProjection_le Ω)

theorem shellBlockPerturbation_hilbertSchmidtSq_le (Ω : Opens (Point d))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    hilbertSchmidtSq (shellBlockPerturbation Ω h hk t) ≤
      32 * hilbertSchmidtSq (shellNumeratorCommutator Ω h hk t) +
        8 * (hilbertSchmidtSq (wholeSpacePerturbation Ω .inside h hk t) +
          hilbertSchmidtSq (wholeSpacePerturbation Ω .outside h hk t)) := by
  rw [shellBlockPerturbation_decomposition, shellSwitchCommutator_eq]
  apply (hilbertSchmidtSq_add_le _ _).trans
  apply (mul_le_mul_right (add_le_add
    ((hilbertSchmidtSq_projection_switch_right_le Ω _).trans
      (signedCommutatorBlock_hilbertSchmidtSq_le _))
    ((hilbertSchmidtSq_switch_conjugate_le Ω _).trans
      (diagonalBlock_hilbertSchmidtSq_le _ _))) 2).trans_eq
  ring

theorem signedBlockPerturbation_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (A P Q : FreeL2 d →L[ℂ] FreeL2 d) :
    hilbertSchmidtSq (signedCommutatorBlock A * positionBlockProjection Ω * positionSwitch Ω +
      positionSwitch Ω * blockOperator P 0 0 Q * positionSwitch Ω) ≤
        32 * hilbertSchmidtSq A + 8 * (hilbertSchmidtSq P + hilbertSchmidtSq Q) := by
  apply (hilbertSchmidtSq_add_le _ _).trans
  apply (mul_le_mul_right (add_le_add
    ((hilbertSchmidtSq_projection_switch_right_le Ω _).trans
      (signedCommutatorBlock_hilbertSchmidtSq_le A))
    ((hilbertSchmidtSq_switch_conjugate_le Ω _).trans
      (diagonalBlock_hilbertSchmidtSq_le P Q))) 2).trans_eq
  ring

def shellNumeratorCommutatorHeatConstant (C : ℝ) : ℝ :=
  weightedEdgeHeatConstant (edgeProfileConstant C .numerator)
    (edgeProfileDegree .numerator) 0 * Real.exp 1

def shellBlockPerturbationHeatConstant (C : ℝ) : ℝ :=
  32 * shellNumeratorCommutatorHeatConstant C + 16 * wholeSpacePerturbationConstant C

theorem shellNumeratorCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d)))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hd : 4 ≤ d) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq (shellNumeratorCommutator Ω h hk t) ≤
      ENNReal.ofReal (shellNumeratorCommutatorHeatConstant C * relativeHeatMass Ω hfinite) := by
  change hilbertSchmidtSq (positionCommutator Ω
    (shellProfileSymbol (edgeProfile k .numerator) (edgeProfileConstant C .numerator)
      (edgeProfileDegree .numerator) (h.profiles .numerator)
        (by unfold edgeProfile; fun_prop) t)) ≤ _
  convert shellCommutator_hilbertSchmidtSq_heat_le Ω hfinite hpos
    (h.profiles .numerator) (by unfold edgeProfile; fun_prop) hd ht ht1 using 1
  dsimp only [relativeHeatMass, shellNumeratorCommutatorHeatConstant]
  congr 1
  ring

theorem shellBlockPerturbation_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d)))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq (shellBlockPerturbation Ω h hk t) ≤
      ENNReal.ofReal (shellBlockPerturbationHeatConstant C * relativeHeatMass Ω hfinite) := by
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hA := shellNumeratorCommutator_heat_le Ω hfinite hpos h hk hd ht ht1
  have hP := wholeSpacePerturbation_heat_le Ω hfinite hpos .inside h hk hroot hd ht ht1
  have hQ := wholeSpacePerturbation_heat_le Ω hfinite hpos .outside h hk hroot hd ht ht1
  have hD : 0 ≤ wholeSpacePerturbationConstant C := by
    have h₁ := weightedEdgeHeatConstant_nonneg C 0 3
    have h₂ := weightedEdgeHeatConstant_nonneg (edgeProfileConstant C .xroot) 1 1
    have h₃ := (midpointConstant_pos 2).le
    have h₄ := (midpointHeatConstant_pos 2).le
    unfold wholeSpacePerturbationConstant
    change 0 ≤ 4 * ((edgeProfileConstant C .defect) ^ 2 *
      weightedEdgeHeatConstant C 0 3 * Real.exp 1 +
      C ^ 2 * weightedEdgeHeatConstant (edgeProfileConstant C .xroot) 1 1 * Real.exp 1 +
      5 * weightedEdgeHeatConstant (edgeProfileConstant C .square) 1 1 * Real.exp 1 +
      midpointConstant 2 * Real.exp 1 * midpointHeatConstant 2)
    have h₅ := weightedEdgeHeatConstant_nonneg (edgeProfileConstant C .square) 1 1
    positivity
  apply (shellBlockPerturbation_hilbertSchmidtSq_le Ω h hk t).trans
  apply (add_le_add (mul_le_mul_right hA 32)
    (mul_le_mul_right (add_le_add hP hQ) 8)).trans_eq
  rw [show (32 : ℝ≥0∞) = ENNReal.ofReal (32 : ℝ) by norm_num,
    show (8 : ℝ≥0∞) = ENNReal.ofReal (8 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32),
    ← ENNReal.ofReal_add (mul_nonneg hD hB) (mul_nonneg hD hB),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    ← ENNReal.ofReal_add (by
      exact mul_nonneg (by positivity) (mul_nonneg
        (mul_nonneg (weightedEdgeHeatConstant_nonneg _ _ _) (Real.exp_pos _).le) hB))
      (by positivity)]
  congr 1
  unfold shellBlockPerturbationHeatConstant
  ring

theorem shellProjectionFreeCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d)))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hd : 4 ≤ d) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq (positionBlockProjection Ω * shellBlockFree h hk t -
      shellBlockFree h hk t * positionBlockProjection Ω) ≤
        ENNReal.ofReal (4 * shellNumeratorCommutatorHeatConstant C *
          relativeHeatMass Ω hfinite) := by
  rw [shellProjectionFreeCommutator_eq]
  apply (firstCommutatorBlock_hilbertSchmidtSq_le _).trans
  apply (mul_le_mul_right
    (shellNumeratorCommutator_heat_le Ω hfinite hpos h hk hd ht ht1) 4).trans_eq
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  ring

end HighDimensionalNeumannPolya
