module

public import HighDimensionalNeumannPolya.ShellTestMultiplier

/-!
The test multiplier is exactly unchanged for small edge cutoffs when
the test vanishes near zero. The genuine cross-channel linear trace
then converges uniformly relative to the heat mass.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem test_numerator_regularization_eq {g : ℝ → ℂ} {β a : ℝ}
    (ha : 0 < a) (haβ : a ^ 2 ≤ β) (hzero : ∀ y, y ≤ β → g y = 0) (x : ℝ) :
    g (regularizedEdgeProfile a .numerator x) = g (sharpEdgeProfile .numerator x) := by
  by_cases hx : a ≤ x
  · rw [regularizedEdgeProfile_eq_sharp ha hx]
  · have hmax : max x 0 ≤ a := max_le (le_of_not_ge hx) ha.le
    have hs : max x 0 ^ 2 ≤ β :=
      (pow_le_pow_left₀ (le_max_right x 0) hmax 2).trans haβ
    rw [regularizedEdgeProfile_numerator, sharpEdgeProfile_numerator,
      hzero _ ((FrozenTrial.cutoffM_le_positive_sq ha x).trans hs), hzero _ hs]

variable {d : ℕ}

theorem shellTestSymbol_regularization_operator_eq {g : ℝ → ℂ}
    (hg : Measurable g) (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b) {β a : ℝ}
    (ha : 0 < a) (haβ : a ^ 2 ≤ β) (hzero : ∀ y, y ≤ β → g y = 0) (t : ℝ) :
    (shellTestSymbol (d := d) g hg b hgb (regularizedRoot_edgeBounds ha)
      (FrozenTrial.cutoffRoot_continuous a).measurable t).operator volume =
    (shellTestSymbol g hg b hgb sharpRoot_edgeBounds
      Real.continuous_sqrt.measurable t).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  exact test_numerator_regularization_eq ha haβ hzero (shellX d t ξ)

theorem shellCrossLinearTerm_trace_difference_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {L β a s : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    (ha : 0 < a) (haβ : a ^ 2 ≤ β) (hzero : ∀ y, y ≤ β → g y = 0)
    (hs : 0 ≤ s) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hΔ : hilbertSchmidtSq
      (shellNumeratorCommutator Ω (regularizedRoot_edgeBounds ha)
          (FrozenTrial.cutoffRoot_continuous a).measurable t -
        shellNumeratorCommutator Ω sharpRoot_edgeBounds
          Real.continuous_sqrt.measurable t) ≤
        ENNReal.ofReal (s ^ 2 * relativeHeatMass Ω hfinite)) :
    ‖operatorTrace (shellCrossLinearTerm Ω g hg b hgb (regularizedRoot_edgeBounds ha)
        (FrozenTrial.cutoffRoot_continuous a).measurable t) -
      operatorTrace (shellCrossLinearTerm Ω g hg b hgb sharpRoot_edgeBounds
        Real.continuous_sqrt.measurable t)‖ ≤
      L * Real.sqrt (shellNumeratorCommutatorHeatConstant 1) * s *
        relativeHeatMass Ω hfinite := by
  let F := (shellTestSymbol (d := d) g hg b hgb sharpRoot_edgeBounds
    Real.continuous_sqrt.measurable t).operator volume
  let P := positionProjection Ω
  let M := edgeShellMultiplier (d := d) sharpRoot_edgeBounds
    Real.continuous_sqrt.measurable t .numerator
  let M' := edgeShellMultiplier (d := d) (regularizedRoot_edgeBounds ha)
    (FrozenTrial.cutoffRoot_continuous a).measurable t .numerator
  let B := relativeHeatMass Ω hfinite
  let K := shellNumeratorCommutatorHeatConstant 1
  have hB : 0 ≤ B := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hK : 0 ≤ K := shellNumeratorCommutatorHeatConstant_nonneg 1
  have hbF := shellTestSymbol_commutator_heat_le Ω hfinite hpos hd hg b hgb hL hLip
    sharpRoot_edgeBounds Real.continuous_sqrt.measurable ht ht1
  have hbM := shellNumeratorCommutator_heat_le Ω hfinite hpos sharpRoot_edgeBounds
    Real.continuous_sqrt.measurable hd ht ht1
  have hbM' := shellNumeratorCommutator_heat_le Ω hfinite hpos (regularizedRoot_edgeBounds ha)
    (FrozenTrial.cutoffRoot_continuous a).measurable hd ht ht1
  have hrF : hilbertSchmidtNorm (F * P - P * F) ^ 2 ≤ (L ^ 2 * K) * B :=
    hilbertSchmidtNorm_sq_le_of_bound (by positivity) hbF
  have hrΔ : hilbertSchmidtNorm ((M' * P - P * M') - (M * P - P * M)) ^ 2 ≤ s ^ 2 * B :=
    hilbertSchmidtNorm_sq_le_of_bound (by positivity) hΔ
  have hFn := hilbertSchmidtNorm_le_sqrt_product (by positivity : 0 ≤ L ^ 2 * K) hrF
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL] at hFn
  have hΔn := hilbertSchmidtNorm_le_scale_sqrt hs hrΔ
  dsimp only [shellCrossLinearTerm]
  rw [shellTestSymbol_regularization_operator_eq hg b hgb ha haβ hzero]
  apply (crossChannelProduct_trace_difference_norm_le (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (hbF.trans_lt ENNReal.ofReal_lt_top)
    (hbM.trans_lt ENNReal.ofReal_lt_top) (hbM'.trans_lt ENNReal.ofReal_lt_top)).trans
  change hilbertSchmidtNorm (F * P - P * F) *
    hilbertSchmidtNorm ((M' * P - P * M') - (M * P - P * M)) ≤ L * Real.sqrt K * s * B
  calc
    _ ≤ (L * Real.sqrt K * Real.sqrt B) * (s * Real.sqrt B) :=
      mul_le_mul hFn hΔn (hilbertSchmidtNorm_nonneg _) (by positivity)
    _ = _ := by ring_nf; rw [Real.sq_sqrt hB]; ring

theorem shellCrossLinearTerm_uniform_relative_convergence
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {L β : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    (hβ : 0 < β) (hzero : ∀ y, y ≤ β → g y = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ) (_hd : 4 ≤ d) (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞)
        (_hpos : 0 < volume (Ω : Set (Point d))),
        ∀ (t : ℝ) (_ht : 0 ≤ t) (_ht1 : t ≤ 1)
          (a : ℝ) (ha : 0 < a), a < δ →
          ‖operatorTrace (shellCrossLinearTerm Ω g hg b hgb (regularizedRoot_edgeBounds ha)
              (FrozenTrial.cutoffRoot_continuous a).measurable t) -
            operatorTrace (shellCrossLinearTerm Ω g hg b hgb sharpRoot_edgeBounds
              Real.continuous_sqrt.measurable t)‖ ≤ ε * relativeHeatMass Ω hfinite := by
  intro ε hε
  let K := L * Real.sqrt (shellNumeratorCommutatorHeatConstant 1)
  have hK : 0 ≤ K := mul_nonneg hL (Real.sqrt_nonneg _)
  let s := ε / (K + 1)
  have hs : 0 < s := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁, hconv⟩ := shellNumeratorCommutator_difference_uniform_convergence
    (s ^ 2) (sq_pos_of_pos hs)
  refine ⟨min δ₁ (Real.sqrt β), lt_min hδ₁ (Real.sqrt_pos.mpr hβ), ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have ha₁ := (lt_min_iff.mp haδ).1
  have haβ : a ^ 2 ≤ β := by
    have h := pow_le_pow_left₀ ha.le (lt_min_iff.mp haδ).2.le 2
    rwa [Real.sq_sqrt hβ.le] at h
  have hKs : K * s ≤ ε := by
    have he : (K + 1) * s = ε := by
      dsimp only [s]
      exact mul_div_cancel₀ ε (by positivity : K + 1 ≠ 0)
    nlinarith only [he, hs.le]
  apply (shellCrossLinearTerm_trace_difference_heat_le Ω hfinite hpos hd hg b hgb hL hLip
    ha haβ hzero hs.le ht ht1 (hconv d hd Ω hfinite hpos t ht ht1 a ha ha₁)).trans
  change (K * s) * relativeHeatMass Ω hfinite ≤ ε * relativeHeatMass Ω hfinite
  exact mul_le_mul_of_nonneg_right hKs (relativeHeatMass_nonneg Ω hfinite hpos hd)

end HighDimensionalNeumannPolya
