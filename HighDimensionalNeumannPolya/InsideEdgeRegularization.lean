module

public import HighDimensionalNeumannPolya.InsideProductRegularization

/-!
Uniform relative continuity of the first two inside traces, for all
edge profiles. The same scalar test is used after removing the cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def edgeCommutatorHeatConstant (C : ℝ) (f : EdgeKind) : ℝ :=
  weightedEdgeHeatConstant (edgeProfileConstant C f) (edgeProfileDegree f) 0 * Real.exp 1

theorem edgeCommutatorHeatConstant_nonneg (C : ℝ) (f : EdgeKind) :
    0 ≤ edgeCommutatorHeatConstant C f :=
  mul_nonneg (weightedEdgeHeatConstant_nonneg _ _ _) (Real.exp_pos 1).le

theorem edgeCommutator_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (f : EdgeKind) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq (edgeShellMultiplier h hk t f * positionProjection Ω -
      positionProjection Ω * edgeShellMultiplier h hk t f) ≤
        ENNReal.ofReal (edgeCommutatorHeatConstant C f * relativeHeatMass Ω hfinite) := by
  have he := shellCommutator_hilbertSchmidtSq_heat_le Ω hfinite hpos (h.profiles f)
    (by cases f <;> unfold edgeProfile <;> fun_prop) hd ht ht1
  simpa only [positionCommutator, ← ContinuousLinearMap.mul_def, edgeShellMultiplier,
    shellProfileMultiplier, edgeCommutatorHeatConstant, relativeHeatMass, mul_assoc] using he

theorem edgeCommutator_difference_uniform_relative (f : EdgeKind) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          hilbertSchmidtSq
            ((edgeShellMultiplier (regularizedRoot_edgeBounds ha)
                (FrozenTrial.cutoffRoot_continuous a).measurable t f * positionProjection Ω -
              positionProjection Ω * edgeShellMultiplier (regularizedRoot_edgeBounds ha)
                (FrozenTrial.cutoffRoot_continuous a).measurable t f) -
            (edgeShellMultiplier sharpRoot_edgeBounds Real.continuous_sqrt.measurable t f *
                positionProjection Ω - positionProjection Ω *
              edgeShellMultiplier sharpRoot_edgeBounds Real.continuous_sqrt.measurable t f)) ≤
            ENNReal.ofReal (ε * relativeHeatMass Ω hfinite) := by
  intro ε hε
  obtain ⟨δ, hδ, hconv⟩ := profileCommutator_difference_uniform_convergence f ε hε
  refine ⟨δ, hδ, ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  simpa only [regularizedProfileCommutator, sharpProfileCommutator, positionCommutator,
    ← ContinuousLinearMap.mul_def, edgeShellMultiplier, regularizedEdgeProfile,
    sharpEdgeProfile, shellProfileMultiplier, relativeHeatMass, mul_assoc] using
    hconv d hd Ω hfinite hpos t ht ht1 a ha haδ

def edgeInsideLinearProduct (Ω : Opens (Point d))
    (g : ℝ → ℂ) (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (t : ℝ) (l f : EdgeKind) : FreeL2 d →L[ℂ] FreeL2 d :=
  insideLinearProduct (positionProjection Ω)
    ((shellTestSymbol g hg b hb h hk t).operator volume)
    (edgeShellMultiplier h hk t l) (edgeShellMultiplier h hk t f) 1

theorem edgeInsideLinearProduct_uniform_relative_convergence
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {β : ℝ} (hβ : 0 < β) (hzero : ∀ y, y ≤ β → g y = 0) (l f : EdgeKind) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          ‖operatorTrace (edgeInsideLinearProduct Ω g hg b hb (regularizedRoot_edgeBounds ha)
              (FrozenTrial.cutoffRoot_continuous a).measurable t l f) -
            operatorTrace (edgeInsideLinearProduct Ω g hg b hb sharpRoot_edgeBounds
              Real.continuous_sqrt.measurable t l f)‖ ≤ ε * relativeHeatMass Ω hfinite := by
  intro ε hε
  let A := edgeCommutatorHeatConstant 1 l
  let B := edgeCommutatorHeatConstant FrozenTrial.edgeDerivativeConstant f
  let K := (b : ℝ) * (Real.sqrt A + Real.sqrt B)
  let s := ε / (K + 1)
  have hK : 0 ≤ K := mul_nonneg b.coe_nonneg (add_nonneg
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hs : 0 < s := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁, hconv₁⟩ := edgeCommutator_difference_uniform_relative l
    (s ^ 2) (sq_pos_of_pos hs)
  obtain ⟨δ₂, hδ₂, hconv₂⟩ := edgeCommutator_difference_uniform_relative f
    (s ^ 2) (sq_pos_of_pos hs)
  refine ⟨min (Real.sqrt β) (min δ₁ δ₂),
    lt_min (Real.sqrt_pos.mpr hβ) (lt_min hδ₁ hδ₂), ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have haβ : a ^ 2 ≤ β := by
    have he := pow_le_pow_left₀ ha.le (lt_min_iff.mp haδ).1.le 2
    rwa [Real.sq_sqrt hβ.le] at he
  have h₁ := edgeCommutator_heat_le Ω hfinite hpos hd sharpRoot_edgeBounds
    Real.continuous_sqrt.measurable l ht ht1
  have h₁' := edgeCommutator_heat_le Ω hfinite hpos hd (regularizedRoot_edgeBounds ha)
    (FrozenTrial.cutoffRoot_continuous a).measurable l ht ht1
  have h₂ := edgeCommutator_heat_le Ω hfinite hpos hd sharpRoot_edgeBounds
    Real.continuous_sqrt.measurable f ht ht1
  have h₂' := edgeCommutator_heat_le Ω hfinite hpos hd (regularizedRoot_edgeBounds ha)
    (FrozenTrial.cutoffRoot_continuous a).measurable f ht ht1
  have h₂hs : IsHilbertSchmidt
      (edgeShellMultiplier sharpRoot_edgeBounds Real.continuous_sqrt.measurable t f *
        positionProjection Ω - positionProjection Ω *
          edgeShellMultiplier sharpRoot_edgeBounds Real.continuous_sqrt.measurable t f) :=
    h₂.trans_lt ENNReal.ofReal_lt_top
  have hΔ₁ := hconv₁ d hd Ω hfinite hpos t ht ht1 a ha
    (lt_min_iff.mp (lt_min_iff.mp haδ).2).1
  have hΔ₂ := hconv₂ d hd Ω hfinite hpos t ht ht1 a ha
    (lt_min_iff.mp (lt_min_iff.mp haδ).2).2
  have hsmall : K * s ≤ ε := by
    have he : (K + 1) * s = ε := mul_div_cancel₀ ε (by positivity : K + 1 ≠ 0)
    nlinarith only [he, hs.le]
  unfold edgeInsideLinearProduct
  rw [shellTestSymbol_regularization_operator_eq hg b hb ha haβ hzero]
  apply (insideLinearProduct_trace_difference_heat_le (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (norm_positionComplement_le Ω) b.coe_nonneg
    (edgeCommutatorHeatConstant_nonneg 1 l)
    (edgeCommutatorHeatConstant_nonneg FrozenTrial.edgeDerivativeConstant f) hs.le
    (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (BoundedSymbol.norm_operator_le _ volume) h₁
    (h₁'.trans_lt ENNReal.ofReal_lt_top)
    (by simpa only [mul_one] using h₂hs)
    (by simpa only [mul_one] using h₂') hΔ₁
    (by simpa only [mul_one] using hΔ₂)).trans
  exact mul_le_mul_of_nonneg_right hsmall (relativeHeatMass_nonneg Ω hfinite hpos hd)

end HighDimensionalNeumannPolya
