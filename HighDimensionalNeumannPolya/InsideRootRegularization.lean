module

public import HighDimensionalNeumannPolya.InsideEdgeRegularization

/-!
The third inside trace retains its outside root. Adjoint symmetry
transfers the already proved left-factor regularization estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem rightCommutator_difference_adjoint
    {P K S K' S' : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) (hK : IsSelfAdjoint K) (hS : IsSelfAdjoint S)
    (hK' : IsSelfAdjoint K') (hS' : IsSelfAdjoint S') :
    (((S' * P - P * S') * K' * P) - ((S * P - P * S) * K * P)).adjoint =
      -(P * (K' * (S' * P - P * S') - K * (S * P - P * S))) := by
  simp only [ContinuousLinearMap.mul_def, map_sub,
    ContinuousLinearMap.adjoint_comp, hP.adjoint_eq, hK.adjoint_eq, hS.adjoint_eq,
    hK'.adjoint_eq, hS'.adjoint_eq]
  simp only [← ContinuousLinearMap.mul_def]
  noncomm_ring

theorem hilbertSchmidtSq_rightCommutator_difference_le
    {P K S K' S' : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) (hnP : ‖P‖ ≤ 1)
    (hK : IsSelfAdjoint K) (hS : IsSelfAdjoint S)
    (hK' : IsSelfAdjoint K') (hS' : IsSelfAdjoint S') :
    hilbertSchmidtSq (((S' * P - P * S') * K' * P) - ((S * P - P * S) * K * P)) ≤
      hilbertSchmidtSq (K' * (S' * P - P * S') - K * (S * P - P * S)) := by
  rw [← hilbertSchmidtSq_adjoint, rightCommutator_difference_adjoint hP hK hS hK' hS',
    hilbertSchmidtSq_neg]
  simpa only [mul_one] using hilbertSchmidtSq_mul_contractions
    (K' * (S' * P - P * S') - K * (S * P - P * S)) P 1 hnP
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H))

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem edgeShellMultiplier_isSelfAdjoint
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (t : ℝ) (f : EdgeKind) :
    IsSelfAdjoint (edgeShellMultiplier (d := d) h hk t f) :=
  BoundedSymbol.operator_selfAdjoint _ volume (fun ξ => by
    simp only [shellProfileSymbol, Complex.conj_ofReal])

def insideRootRightHeatConstant (C : ℝ) : ℝ :=
  C ^ 2 * weightedEdgeHeatConstant (edgeProfileConstant C .square) 1 1 * Real.exp 1

theorem insideRootRightHeatConstant_nonneg (C : ℝ) :
    0 ≤ insideRootRightHeatConstant C :=
  mul_nonneg (mul_nonneg (sq_nonneg C) (weightedEdgeHeatConstant_nonneg _ _ _))
    (Real.exp_pos 1).le

theorem insideRootRightFactor_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq
      ((edgeShellMultiplier h hk t .square * positionProjection Ω -
        positionProjection Ω * edgeShellMultiplier h hk t .square) *
          (edgeShellMultiplier h hk t .root * positionProjection Ω)) ≤
      ENNReal.ofReal (insideRootRightHeatConstant C * relativeHeatMass Ω hfinite) := by
  have hr := shellRightFactorCommutator_heat_le Ω hfinite hpos (h.profiles .square) h
    (by unfold edgeProfile; fun_prop) hk hd ht ht1
  have hc := hilbertSchmidtSq_comp_contraction_right
    ((edgeShellMultiplier h hk t .square * positionProjection Ω -
      positionProjection Ω * edgeShellMultiplier h hk t .square) *
        edgeShellMultiplier h hk t .root) (positionProjection Ω)
    (norm_positionProjection_apply_le Ω)
  apply (show hilbertSchmidtSq
      ((edgeShellMultiplier h hk t .square * positionProjection Ω -
        positionProjection Ω * edgeShellMultiplier h hk t .square) *
          (edgeShellMultiplier h hk t .root * positionProjection Ω)) ≤
      hilbertSchmidtSq
        ((edgeShellMultiplier h hk t .square * positionProjection Ω -
          positionProjection Ω * edgeShellMultiplier h hk t .square) *
            edgeShellMultiplier h hk t .root) by
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hc).trans
  simpa only [positionCommutator, ← ContinuousLinearMap.mul_def, edgeShellMultiplier,
    shellProfileMultiplier, edgeProfile, edgeProfileConstant, edgeProfileDegree,
    insideRootRightHeatConstant, relativeHeatMass, mul_assoc] using hr

theorem insideRootRightFactor_difference_uniform_relative :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          hilbertSchmidtSq
            (((edgeShellMultiplier (regularizedRoot_edgeBounds ha)
                (FrozenTrial.cutoffRoot_continuous a).measurable t .square * positionProjection Ω -
              positionProjection Ω * edgeShellMultiplier (regularizedRoot_edgeBounds ha)
                (FrozenTrial.cutoffRoot_continuous a).measurable t .square) *
                (edgeShellMultiplier (regularizedRoot_edgeBounds ha)
                  (FrozenTrial.cutoffRoot_continuous a).measurable t .root * positionProjection Ω)) -
            ((edgeShellMultiplier sharpRoot_edgeBounds Real.continuous_sqrt.measurable t .square *
                positionProjection Ω - positionProjection Ω *
              edgeShellMultiplier sharpRoot_edgeBounds Real.continuous_sqrt.measurable t .square) *
                (edgeShellMultiplier sharpRoot_edgeBounds Real.continuous_sqrt.measurable t .root *
                  positionProjection Ω))) ≤ ENNReal.ofReal (ε * relativeHeatMass Ω hfinite) := by
  intro ε hε
  obtain ⟨δ, hδ, hconv⟩ := edgeLeftCommutatorFactor_difference_uniform_convergence
    .inside .root .square ε hε
  refine ⟨δ, hδ, ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  apply (show hilbertSchmidtSq _ ≤ hilbertSchmidtSq
    (edgeLeftCommutatorFactor Ω .inside (regularizedRoot_edgeBounds ha)
        (FrozenTrial.cutoffRoot_continuous a).measurable t .root .square -
      edgeLeftCommutatorFactor Ω .inside sharpRoot_edgeBounds
        Real.continuous_sqrt.measurable t .root .square) by
    simpa only [edgeLeftCommutatorFactor, channelProjection, ← ContinuousLinearMap.mul_def,
      mul_assoc] using hilbertSchmidtSq_rightCommutator_difference_le
        (positionProjection_selfAdjoint Ω) (norm_positionProjection_le Ω)
        (edgeShellMultiplier_isSelfAdjoint sharpRoot_edgeBounds
          Real.continuous_sqrt.measurable t .root)
        (edgeShellMultiplier_isSelfAdjoint sharpRoot_edgeBounds
          Real.continuous_sqrt.measurable t .square)
        (edgeShellMultiplier_isSelfAdjoint (regularizedRoot_edgeBounds ha)
          (FrozenTrial.cutoffRoot_continuous a).measurable t .root)
        (edgeShellMultiplier_isSelfAdjoint (regularizedRoot_edgeBounds ha)
          (FrozenTrial.cutoffRoot_continuous a).measurable t .square)).trans
  exact hconv d hd Ω hfinite hpos t ht ht1 a ha haδ

theorem shellInsideRootProduct_uniform_relative_convergence
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {β : ℝ} (hβ : 0 < β) (hzero : ∀ y, y ≤ β → g y = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          ‖operatorTrace (shellInsideRootProduct Ω g hg b hb (regularizedRoot_edgeBounds ha)
              (FrozenTrial.cutoffRoot_continuous a).measurable t) -
            operatorTrace (shellInsideRootProduct Ω g hg b hb sharpRoot_edgeBounds
              Real.continuous_sqrt.measurable t)‖ ≤ ε * relativeHeatMass Ω hfinite := by
  intro ε hε
  let A := edgeCommutatorHeatConstant 1 .root
  let B := insideRootRightHeatConstant FrozenTrial.edgeDerivativeConstant
  let K := (b : ℝ) * (Real.sqrt A + Real.sqrt B)
  let s := ε / (K + 1)
  have hK : 0 ≤ K := mul_nonneg b.coe_nonneg (add_nonneg
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hs : 0 < s := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁, hconv₁⟩ := edgeCommutator_difference_uniform_relative .root
    (s ^ 2) (sq_pos_of_pos hs)
  obtain ⟨δ₂, hδ₂, hconv₂⟩ := insideRootRightFactor_difference_uniform_relative
    (s ^ 2) (sq_pos_of_pos hs)
  refine ⟨min (Real.sqrt β) (min δ₁ δ₂),
    lt_min (Real.sqrt_pos.mpr hβ) (lt_min hδ₁ hδ₂), ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have haβ : a ^ 2 ≤ β := by
    have he := pow_le_pow_left₀ ha.le (lt_min_iff.mp haδ).1.le 2
    rwa [Real.sq_sqrt hβ.le] at he
  have h₁ := edgeCommutator_heat_le Ω hfinite hpos hd sharpRoot_edgeBounds
    Real.continuous_sqrt.measurable .root ht ht1
  have h₁' := edgeCommutator_heat_le Ω hfinite hpos hd (regularizedRoot_edgeBounds ha)
    (FrozenTrial.cutoffRoot_continuous a).measurable .root ht ht1
  have h₂ := insideRootRightFactor_heat_le Ω hfinite hpos hd sharpRoot_edgeBounds
    Real.continuous_sqrt.measurable ht ht1
  have h₂' := insideRootRightFactor_heat_le Ω hfinite hpos hd (regularizedRoot_edgeBounds ha)
    (FrozenTrial.cutoffRoot_continuous a).measurable ht ht1
  have hΔ₁ := hconv₁ d hd Ω hfinite hpos t ht ht1 a ha
    (lt_min_iff.mp (lt_min_iff.mp haδ).2).1
  have hΔ₂ := hconv₂ d hd Ω hfinite hpos t ht ht1 a ha
    (lt_min_iff.mp (lt_min_iff.mp haδ).2).2
  have hsmall : K * s ≤ ε := by
    have he : (K + 1) * s = ε := mul_div_cancel₀ ε (by positivity : K + 1 ≠ 0)
    nlinarith only [he, hs.le]
  unfold shellInsideRootProduct
  rw [shellTestSymbol_regularization_operator_eq hg b hb ha haβ hzero]
  apply (insideLinearProduct_trace_difference_heat_le (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (norm_positionComplement_le Ω) b.coe_nonneg
    (edgeCommutatorHeatConstant_nonneg 1 .root)
    (insideRootRightHeatConstant_nonneg FrozenTrial.edgeDerivativeConstant) hs.le
    (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (BoundedSymbol.norm_operator_le _ volume) h₁
    (h₁'.trans_lt ENNReal.ofReal_lt_top)
    (h₂.trans_lt ENNReal.ofReal_lt_top) h₂' hΔ₁ hΔ₂).trans
  exact mul_le_mul_of_nonneg_right hsmall (relativeHeatMass_nonneg Ω hfinite hpos hd)

end HighDimensionalNeumannPolya
