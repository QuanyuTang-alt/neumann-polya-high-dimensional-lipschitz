module

public import HighDimensionalNeumannPolya.DoubleMainRegularization

/-!
Uniform relative continuity of the complete inside double trace,
including its genuine compression error.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
theorem operatorTrace_sub_of_isTraceClass {A B : H →L[ℂ] H}
    (hA : IsTraceClass A) (hB : IsTraceClass B) :
    operatorTrace (A - B) = operatorTrace A - operatorTrace B := by
  let T : TraceOperator H H := ⟨A, hA⟩
  let S : TraceOperator H H := ⟨B, hB⟩
  change TraceOperator.trace (T - S) = TraceOperator.trace T - TraceOperator.trace S
  exact map_sub _ _ _

theorem doubleCompressionError_trace_difference_le {P F L L' : H →L[ℂ] H}
    (hP : P * P = P) (hnQ : ‖1 - P‖ ≤ 1)
    (hF : IsHilbertSchmidt (F * P - P * F))
    (hL : IsHilbertSchmidt L) (hL' : IsHilbertSchmidt L') :
    ‖operatorTrace (doubleCompressionError P F L') -
      operatorTrace (doubleCompressionError P F L)‖ ≤
        hilbertSchmidtNorm (F * P - P * F) * hilbertSchmidtNorm (L' - L) := by
  rw [← operatorTrace_sub_of_isTraceClass
    (doubleCompressionError_isTraceClass hP hF hL')
    (doubleCompressionError_isTraceClass hP hF hL)]
  have he : doubleCompressionError P F L' - doubleCompressionError P F L =
      doubleCompressionError P F (L' - L) := by
    simp only [doubleCompressionError, mul_sub]
  rw [he]
  exact doubleCompressionError_trace_norm_le hP hnQ hF (hL'.sub hL)

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def doubleErrorRegularizationHeatConstant (L : ℝ) : ℝ :=
  L * Real.sqrt (shellNumeratorCommutatorHeatConstant 1) *
    Real.sqrt (2 * (midpointConstant 1 * Real.exp 1 * midpointHeatConstant 2))

theorem doubleError_regularization_difference_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let F := (shellTestSymbol g hg b hb sharpRoot_edgeBounds
      Real.continuous_sqrt.measurable t).operator volume
    ‖operatorTrace (doubleCompressionError (positionProjection Ω) F
        (regularizedRootDoubleCommutator Ω a ha t)) -
      operatorTrace (doubleCompressionError (positionProjection Ω) F
        (sharpRootDoubleCommutator Ω t))‖ ≤
      doubleErrorRegularizationHeatConstant L * Real.sqrt a * relativeHeatMass Ω hfinite := by
  dsimp only
  let F := (shellTestSymbol (d := d) g hg b hb sharpRoot_edgeBounds
    Real.continuous_sqrt.measurable t).operator volume
  let K := 2 * (midpointConstant 1 * Real.exp 1 * midpointHeatConstant 2)
  let B := relativeHeatMass Ω hfinite
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (mul_nonneg
    (mul_nonneg (midpointConstant_pos 1).le (Real.exp_pos 1).le) (midpointHeatConstant_pos 2).le)
  have hB : 0 ≤ B := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hF := shellTestSymbol_commutator_heat_le Ω hfinite hpos hd hg b hb hL hLip
    sharpRoot_edgeBounds Real.continuous_sqrt.measurable ht ht1
  have hD := sharpRootDoubleCommutator_heat_le Ω hfinite hpos hd ht ht1
  have hD' := regularizedRootDoubleCommutator_heat_le Ω hfinite hpos hd ht ht1 ha
  have hΔ : hilbertSchmidtSq (regularizedRootDoubleCommutator Ω a ha t -
      sharpRootDoubleCommutator Ω t) ≤ ENNReal.ofReal ((a * K) * B) := by
    simpa only [K, B, relativeHeatMass, mul_assoc, mul_left_comm, mul_comm] using
      rootDoubleCommutator_difference_heat_le Ω hfinite hpos hd ht ht1 ha
  apply (doubleCompressionError_trace_difference_le (positionProjection_idempotent Ω)
    (norm_positionComplement_le Ω) (hF.trans_lt ENNReal.ofReal_lt_top)
    (hD.trans_lt ENNReal.ofReal_lt_top) (hD'.trans_lt ENNReal.ofReal_lt_top)).trans
  have hnF := hilbertSchmidtNorm_le_sqrt_product
    (mul_nonneg (sq_nonneg L) (shellNumeratorCommutatorHeatConstant_nonneg 1))
    (hilbertSchmidtNorm_sq_le_of_bound
      (mul_nonneg (mul_nonneg (sq_nonneg L)
        (shellNumeratorCommutatorHeatConstant_nonneg 1)) hB) hF)
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL] at hnF
  have hnΔ := hilbertSchmidtNorm_le_sqrt_product (mul_nonneg ha.le hK)
    (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (mul_nonneg ha.le hK) hB) hΔ)
  rw [Real.sqrt_mul ha.le] at hnΔ
  calc
    _ ≤ (L * Real.sqrt (shellNumeratorCommutatorHeatConstant 1) * Real.sqrt B) *
        (Real.sqrt a * Real.sqrt K * Real.sqrt B) :=
      mul_le_mul hnF hnΔ (hilbertSchmidtNorm_nonneg _) (by positivity)
    _ = _ := by
      change _ = L * Real.sqrt (shellNumeratorCommutatorHeatConstant 1) *
        Real.sqrt K * Real.sqrt a * B
      ring_nf
      rw [Real.sq_sqrt hB]
      ring

def insideDoubleRegularizationHeatConstant (b L : ℝ) : ℝ :=
  2 * b * insideDoubleMainHeatConstant 0 + doubleErrorRegularizationHeatConstant L

theorem insideDoubleRegularizationHeatConstant_nonneg {b L : ℝ}
    (hb : 0 ≤ b) (hL : 0 ≤ L) : 0 ≤ insideDoubleRegularizationHeatConstant b L := by
  have hm := midpointConstant_pos 1
  have hh := midpointHeatConstant_pos 1
  unfold insideDoubleRegularizationHeatConstant insideDoubleMainHeatConstant
    doubleErrorRegularizationHeatConstant
  norm_num only [Nat.zero_add]
  positivity

theorem shellInsideDoubleLinearTerm_regularization_difference_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {L β a : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    (ha : 0 < a) (haβ : a ^ 2 ≤ β) (hβ : 0 ≤ β)
    (hzero : ∀ y, y ≤ β → g y = 0) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖operatorTrace (shellInsideDoubleLinearTerm Ω g hg b hb (regularizedRoot_edgeBounds ha)
        (FrozenTrial.cutoffRoot_continuous a).measurable t) -
      operatorTrace (shellInsideDoubleLinearTerm Ω g hg b hb sharpRoot_edgeBounds
        Real.continuous_sqrt.measurable t)‖ ≤
      insideDoubleRegularizationHeatConstant b L * Real.sqrt a * relativeHeatMass Ω hfinite := by
  rw [(shellInsideDoubleLinearTerm_trace_reduction Ω hfinite hpos hd hg (hzero 0 hβ)
      b hb (regularizedRoot_edgeBounds ha) (FrozenTrial.cutoffRoot_continuous a).measurable
      (regularizedRoot_abs_le_sqrt a) ht ht1).2,
    (shellInsideDoubleLinearTerm_trace_reduction Ω hfinite hpos hd hg (hzero 0 hβ)
      b hb sharpRoot_edgeBounds Real.continuous_sqrt.measurable sharpRoot_abs_le_sqrt ht ht1).2]
  unfold shellInsideDoubleCompressionError
  rw [shellTestSymbol_regularization_operator_eq hg b hb ha haβ hzero]
  have hm := doubleMainTrace_regularization_difference_heat_le Ω hfinite hpos hd
    (shellTestSymbol g hg b hb sharpRoot_edgeBounds Real.continuous_sqrt.measurable t)
    (shellTestSymbol_norm_sq_integrable hg (hzero 0 hβ) b hb sharpRoot_edgeBounds
      Real.continuous_sqrt.measurable t) ha ht ht1
  have he := doubleError_regularization_difference_heat_le Ω hfinite hpos hd hg b hb
    hL hLip ha ht ht1
  rw [show ∀ a b c d : ℂ, (a - b) - (c - d) = (a - c) - (b - d) by
    intros; abel]
  exact ((norm_sub_le _ _).trans (add_le_add hm he)).trans_eq (by
    unfold insideDoubleRegularizationHeatConstant
    simp only [shellTestSymbol]
    ring)

theorem shellInsideDoubleLinearTerm_uniform_relative_convergence
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {L β : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    (hβ : 0 < β) (hzero : ∀ y, y ≤ β → g y = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          ‖operatorTrace (shellInsideDoubleLinearTerm Ω g hg b hb (regularizedRoot_edgeBounds ha)
              (FrozenTrial.cutoffRoot_continuous a).measurable t) -
            operatorTrace (shellInsideDoubleLinearTerm Ω g hg b hb sharpRoot_edgeBounds
              Real.continuous_sqrt.measurable t)‖ ≤ ε * relativeHeatMass Ω hfinite := by
  intro ε hε
  let K := insideDoubleRegularizationHeatConstant b L
  let s := ε / (K + 1)
  have hK : 0 ≤ K := insideDoubleRegularizationHeatConstant_nonneg b.coe_nonneg hL
  have hs : 0 < s := div_pos hε (by positivity)
  refine ⟨min (Real.sqrt β) (s ^ 2),
    lt_min (Real.sqrt_pos.mpr hβ) (sq_pos_of_pos hs), ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have haβ : a ^ 2 ≤ β := by
    have he := pow_le_pow_left₀ ha.le (lt_min_iff.mp haδ).1.le 2
    rwa [Real.sq_sqrt hβ.le] at he
  have has : Real.sqrt a ≤ s := by
    simpa only [Real.sqrt_sq hs.le] using Real.sqrt_le_sqrt (lt_min_iff.mp haδ).2.le
  have hsmall : K * Real.sqrt a ≤ ε := by
    have he : (K + 1) * s = ε := mul_div_cancel₀ ε (by positivity : K + 1 ≠ 0)
    exact (mul_le_mul_of_nonneg_left has hK).trans (by nlinarith only [he, hs.le])
  apply (shellInsideDoubleLinearTerm_regularization_difference_heat_le Ω hfinite hpos hd
    hg b hb hL hLip ha haβ hβ.le hzero ht ht1).trans
  exact mul_le_mul_of_nonneg_right hsmall (relativeHeatMass_nonneg Ω hfinite hpos hd)

end HighDimensionalNeumannPolya
