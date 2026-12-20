module

public import HighDimensionalNeumannPolya.RelativeWaveContinuity

/-!
Uniform relative regularization continuity of the actual quadratic
remainder and commutator correction in the manuscript blocks.
The positive scale depends only on the test weight and tolerance.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem sharpRoot_abs_le_sqrt (x : ℝ) : |Real.sqrt x| ≤ Real.sqrt x :=
  (abs_of_nonneg (Real.sqrt_nonneg x)).le

theorem regularizedRoot_abs_le_sqrt (a x : ℝ) :
    |FrozenTrial.cutoffRoot a x| ≤ Real.sqrt x := by
  rw [abs_of_nonneg (FrozenTrial.cutoffRoot_nonneg a x)]
  exact FrozenTrial.cutoffRoot_le_sqrt a x

theorem shellNumeratorCommutatorHeatConstant_nonneg (C : ℝ) :
    0 ≤ shellNumeratorCommutatorHeatConstant C := by
  exact mul_nonneg (weightedEdgeHeatConstant_nonneg _ _ _) (Real.exp_pos 1).le

def relativeBlockHeatConstant : ℝ :=
  shellBlockPerturbationHeatConstant 1 +
    shellBlockPerturbationHeatConstant FrozenTrial.edgeDerivativeConstant +
    4 * shellNumeratorCommutatorHeatConstant 1 +
    4 * shellNumeratorCommutatorHeatConstant FrozenTrial.edgeDerivativeConstant

theorem relativeBlockHeatConstant_nonneg : 0 ≤ relativeBlockHeatConstant := by
  have h₁ := shellBlockPerturbationHeatConstant_nonneg 1
  have h₂ := shellBlockPerturbationHeatConstant_nonneg FrozenTrial.edgeDerivativeConstant
  have h₃ := shellNumeratorCommutatorHeatConstant_nonneg 1
  have h₄ := shellNumeratorCommutatorHeatConstant_nonneg FrozenTrial.edgeDerivativeConstant
  unfold relativeBlockHeatConstant
  positivity

variable {d : ℕ}

theorem shellBlockPerturbation_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsHilbertSchmidt (shellBlockPerturbation Ω h hk t) :=
  (shellBlockPerturbation_heat_le Ω hfinite hpos h hk hroot hd ht ht1).trans_lt
    ENNReal.ofReal_lt_top

theorem hilbertSchmidtSq_reverse_commutator {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A J : H →L[ℂ] H) :
    hilbertSchmidtSq (A * J - J * A) = hilbertSchmidtSq (J * A - A * J) := by
  rw [show A * J - J * A = -(J * A - A * J) by abel, hilbertSchmidtSq_neg]

theorem hilbertSchmidtSq_reverse_commutator_difference {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A B J : H →L[ℂ] H) :
    hilbertSchmidtSq ((B * J - J * B) - (A * J - J * A)) =
      hilbertSchmidtSq ((J * B - B * J) - (J * A - A * J)) := by
  rw [show (B * J - J * B) - (A * J - J * A) =
    -((J * B - B * J) - (J * A - A * J)) by abel, hilbertSchmidtSq_neg]

theorem shellBlockFreeCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq (shellBlockFree h hk t * positionBlockProjection Ω -
      positionBlockProjection Ω * shellBlockFree h hk t) ≤
        ENNReal.ofReal (4 * shellNumeratorCommutatorHeatConstant C *
          relativeHeatMass Ω hfinite) := by
  rw [hilbertSchmidtSq_reverse_commutator]
  exact shellProjectionFreeCommutator_heat_le Ω hfinite hpos h hk hd ht ht1

theorem shellBlockFreeCommutator_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsHilbertSchmidt (shellBlockFree h hk t * positionBlockProjection Ω -
      positionBlockProjection Ω * shellBlockFree h hk t) :=
  (shellBlockFreeCommutator_heat_le Ω hfinite hpos hd h hk ht ht1).trans_lt
    ENNReal.ofReal_lt_top

def shellWaveRemainder (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (w : ℝ → ℂ) : TraceOperator (FreeDouble d) (FreeDouble d) :=
  weightedWaveRemainder w (shellBlockFree h hk t) (shellBlockPerturbation Ω h hk t)
    (shellBlockPerturbation_isHilbertSchmidt Ω hfinite hpos hd h hk hroot ht ht1)

def shellWaveCorrection (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (w : ℝ → ℂ) : TraceOperator (FreeDouble d) (FreeDouble d) :=
  weightedWaveCorrection w (shellBlockFree h hk t) (shellBlockPerturbation Ω h hk t)
    (positionBlockProjection Ω)
    (shellBlockFreeCommutator_isHilbertSchmidt Ω hfinite hpos hd h hk ht ht1)
    (shellBlockPerturbation_isHilbertSchmidt Ω hfinite hpos hd h hk hroot ht ht1)

theorem shellWaveRemainder_operator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {w : ℝ → ℂ} (hw : Integrable w) :
    (shellWaveRemainder Ω hfinite hpos hd h hk hroot t ht ht1 w).operator =
      operatorFourierTest w (shellBlockNumerator Ω h hk t) -
        operatorFourierTest w (shellBlockFree h hk t) -
          operatorFourierLinear w (shellBlockFree h hk t) (shellBlockPerturbation Ω h hk t) := by
  have he : shellBlockFree h hk t + shellBlockPerturbation Ω h hk t =
      shellBlockNumerator Ω h hk t := by
    rw [shellBlockPerturbation]
    abel
  rw [shellWaveRemainder, ← operatorFourierTest_remainder hw
    (shellBlockFree_selfAdjoint h hk t) (shellBlockPerturbation_selfAdjoint Ω h hk t), he]

theorem shellWaveTerms_uniform_relative_convergence {w : ℝ → ℂ} (hw : Integrable w)
    (huw : Integrable (fun u => ‖w u‖ * |u|)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ) (hd : 4 ≤ d) (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞)
        (hpos : 0 < volume (Ω : Set (Point d))),
        ∀ (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
          (a : ℝ) (ha : 0 < a), a < δ →
          ‖shellWaveRemainder Ω hfinite hpos hd (regularizedRoot_edgeBounds ha)
              (FrozenTrial.cutoffRoot_continuous a).measurable (regularizedRoot_abs_le_sqrt a)
                t ht ht1 w -
            shellWaveRemainder Ω hfinite hpos hd sharpRoot_edgeBounds
              Real.continuous_sqrt.measurable sharpRoot_abs_le_sqrt t ht ht1 w‖ ≤
                ε * relativeHeatMass Ω hfinite ∧
          ‖shellWaveCorrection Ω hfinite hpos hd (regularizedRoot_edgeBounds ha)
              (FrozenTrial.cutoffRoot_continuous a).measurable (regularizedRoot_abs_le_sqrt a)
                t ht ht1 w -
            shellWaveCorrection Ω hfinite hpos hd sharpRoot_edgeBounds
              Real.continuous_sqrt.measurable sharpRoot_abs_le_sqrt t ht ht1 w‖ ≤
                ε * relativeHeatMass Ω hfinite := by
  intro ε hε
  obtain ⟨s, hs, hsε⟩ := exists_small_relativeWaveModulus
    (∫ u, ‖w u‖) (∫ u, ‖w u‖ * |u|) relativeBlockHeatConstant hε
  obtain ⟨δE, hδE, hconvE⟩ := shellBlockPerturbation_difference_uniform_convergence
    (s ^ 2) (sq_pos_of_pos hs)
  obtain ⟨δC, hδC, hconvC⟩ := shellProjectionFreeCommutator_difference_uniform_convergence
    (s ^ 2) (sq_pos_of_pos hs)
  refine ⟨min s (min δE δC), lt_min hs (lt_min hδE hδC), ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have has : a ≤ s := (lt_min_iff.mp haδ).1.le
  have haE := (lt_min_iff.mp (lt_min_iff.mp haδ).2).1
  have haC := (lt_min_iff.mp (lt_min_iff.mp haδ).2).2
  let V := relativeHeatMass Ω hfinite
  have hV : 0 ≤ V := relativeHeatMass_nonneg Ω hfinite hpos hd
  let A := shellBlockFree (d := d) sharpRoot_edgeBounds Real.continuous_sqrt.measurable t
  let B := shellBlockFree (d := d) (regularizedRoot_edgeBounds ha)
    (FrozenTrial.cutoffRoot_continuous a).measurable t
  let E := shellBlockPerturbation Ω sharpRoot_edgeBounds Real.continuous_sqrt.measurable t
  let E' := shellBlockPerturbation Ω (regularizedRoot_edgeBounds ha)
    (FrozenTrial.cutoffRoot_continuous a).measurable t
  let J := positionBlockProjection Ω
  have hA : IsSelfAdjoint A := shellBlockFree_selfAdjoint _ _ _
  have hB : IsSelfAdjoint B := shellBlockFree_selfAdjoint _ _ _
  have hSAE : IsSelfAdjoint E := shellBlockPerturbation_selfAdjoint _ _ _ _
  have hSAE' : IsSelfAdjoint E' := shellBlockPerturbation_selfAdjoint _ _ _ _
  have hE : IsHilbertSchmidt E := shellBlockPerturbation_isHilbertSchmidt
    Ω hfinite hpos hd _ _ sharpRoot_abs_le_sqrt ht ht1
  have hE' : IsHilbertSchmidt E' := shellBlockPerturbation_isHilbertSchmidt
    Ω hfinite hpos hd _ _ (regularizedRoot_abs_le_sqrt a) ht ht1
  have hC : IsHilbertSchmidt (A * J - J * A) :=
    shellBlockFreeCommutator_isHilbertSchmidt Ω hfinite hpos hd _ _ ht ht1
  have hC' : IsHilbertSchmidt (B * J - J * B) :=
    shellBlockFreeCommutator_isHilbertSchmidt Ω hfinite hpos hd _ _ ht ht1
  have h₁ := shellBlockPerturbationHeatConstant_nonneg 1
  have h₂ := shellBlockPerturbationHeatConstant_nonneg FrozenTrial.edgeDerivativeConstant
  have h₃ := shellNumeratorCommutatorHeatConstant_nonneg 1
  have h₄ := shellNumeratorCommutatorHeatConstant_nonneg FrozenTrial.edgeDerivativeConstant
  have hM₁ : shellBlockPerturbationHeatConstant 1 ≤ relativeBlockHeatConstant := by
    unfold relativeBlockHeatConstant
    linarith only [h₂, h₃, h₄]
  have hM₂ : shellBlockPerturbationHeatConstant FrozenTrial.edgeDerivativeConstant ≤
      relativeBlockHeatConstant := by
    unfold relativeBlockHeatConstant
    linarith only [h₁, h₃, h₄]
  have hM₃ : 4 * shellNumeratorCommutatorHeatConstant 1 ≤ relativeBlockHeatConstant := by
    unfold relativeBlockHeatConstant
    linarith only [h₁, h₂, h₄]
  have hbE : hilbertSchmidtNorm E ^ 2 ≤ relativeBlockHeatConstant * V :=
    (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg h₁ hV)
      (shellBlockPerturbation_heat_le Ω hfinite hpos sharpRoot_edgeBounds
        Real.continuous_sqrt.measurable sharpRoot_abs_le_sqrt hd ht ht1)).trans
      (mul_le_mul_of_nonneg_right hM₁ hV)
  have hbE' : hilbertSchmidtNorm E' ^ 2 ≤ relativeBlockHeatConstant * V :=
    (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg h₂ hV)
      (shellBlockPerturbation_heat_le Ω hfinite hpos (regularizedRoot_edgeBounds ha)
        (FrozenTrial.cutoffRoot_continuous a).measurable (regularizedRoot_abs_le_sqrt a)
          hd ht ht1)).trans (mul_le_mul_of_nonneg_right hM₂ hV)
  have hbC : hilbertSchmidtNorm (A * J - J * A) ^ 2 ≤ relativeBlockHeatConstant * V :=
    (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (by positivity : 0 ≤ 4 *
        shellNumeratorCommutatorHeatConstant 1) hV)
      (shellBlockFreeCommutator_heat_le Ω hfinite hpos hd sharpRoot_edgeBounds
        Real.continuous_sqrt.measurable ht ht1)).trans (mul_le_mul_of_nonneg_right hM₃ hV)
  have hbΔE : hilbertSchmidtNorm (E' - E) ^ 2 ≤ s ^ 2 * V :=
    hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (sq_nonneg s) hV)
      (hconvE d hd Ω hfinite hpos t ht ht1 a ha haE)
  have hbΔC : hilbertSchmidtNorm ((B * J - J * B) - (A * J - J * A)) ^ 2 ≤ s ^ 2 * V := by
    apply hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (sq_nonneg s) hV)
    rw [hilbertSchmidtSq_reverse_commutator_difference]
    exact hconvC d hd Ω hfinite hpos t ht ht1 a ha haC
  have hbA : ‖B - A‖ ≤ s ^ 2 :=
    (shellBlockFree_regularization_norm_le ha t).trans (pow_le_pow_left₀ ha.le has 2)
  have hsmall : relativeWaveModulus (∫ u, ‖w u‖) (∫ u, ‖w u‖ * |u|)
      relativeBlockHeatConstant s * V ≤ ε * V :=
    mul_le_mul_of_nonneg_right hsε.le hV
  constructor
  · exact (weightedWaveRemainder_relative_difference_le hw huw hA hB hSAE hSAE' hE hE'
      relativeBlockHeatConstant_nonneg hV hs.le hbE hbΔE hbA).trans hsmall
  · exact (weightedWaveCorrection_relative_difference_le hw huw hA hB hC hE hC' hE'
      relativeBlockHeatConstant_nonneg hV hs.le hbC hbE hbE' hbΔC hbΔE hbA).trans hsmall

end HighDimensionalNeumannPolya
