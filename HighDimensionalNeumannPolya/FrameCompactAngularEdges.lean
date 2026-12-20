module

public import HighDimensionalNeumannPolya.FrameCompactAngularProjectionTrace

/-!
Actual supported kernel edges with smooth angular factors at both
endpoints. Their angular commutators retain the same-frame mean square
estimate, with explicit dimension-independent endpoint norm factors.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

structure FrameCompactEdge where
  kind : RadialKernelKind
  left : SmoothAngularRadialWeight
  right : SmoothAngularRadialWeight

def FrameCompactEdge.radial (s : FrameCompactEdge) : SupportedRadialEdge :=
  ⟨s.kind, s.left.radial, s.right.radial⟩

def FrameCompactEdge.Enclosed (v t : ℝ) (s : FrameCompactEdge) : Prop :=
  s.radial.Enclosed v t

def FrameCompactEdge.angularSquareConstant (ε L : ℝ≥0) (T : ℝ)
    (s : FrameCompactEdge) : ℝ :=
  ‖s.left.angular‖ ^ 2 * ‖s.right.angular‖ ^ 2 * s.radial.angularConstant ε L T

theorem FrameCompactEdge.angularSquareConstant_nonneg (ε L : ℝ≥0) (T : ℝ)
    (s : FrameCompactEdge) : 0 ≤ s.angularSquareConstant ε L T :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (angularEdgeHeatConstant_nonneg _ _ _ _ _ _ _)

variable {d : ℕ}

def FrameCompactEdge.operator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (s : FrameCompactEdge) (U : OrthogonalFrame d) : FreeL2 d →L[ℂ] FreeL2 d :=
  (s.left.symbol ε r v U).operator volume * s.kind.operator Ω τ hτ *
    (s.right.symbol ε r v U).operator volume

def FrameCompactEdge.angularOperator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (s : FrameCompactEdge) (U : OrthogonalFrame d) : FreeL2 d →L[ℂ] FreeL2 d :=
  (s.left.symbol ε r v U).operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) (s.kind.operator Ω τ hτ) *
      (s.right.symbol ε r v U).operator volume

theorem FrameCompactEdge.angularOperator_factor (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (s : FrameCompactEdge)
    (U : OrthogonalFrame d) :
    s.angularOperator Ω v τ hτ ε r a U =
      (frameAngularSymbol ε r s.left.angular U).operator volume *
        s.radial.angularOperator Ω v τ hτ ε r a U *
          (frameAngularSymbol ε r s.right.angular U).operator volume := by
  unfold angularOperator SmoothAngularRadialWeight.symbol
    SupportedRadialEdge.angularOperator radial
  simp only [boundedSymbolMul_operator]
  rw [boundedSymbol_operator_mul_comm volume (s.left.radial.symbol v)]
  simp only [mul_assoc]

theorem FrameCompactEdge.symbol_commutator (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (s : FrameCompactEdge)
    (U : OrthogonalFrame d) :
    innerWordCommutator ((frameAngularSymbol ε r a U).operator volume)
      (s.operator Ω v τ hτ ε r U) = s.angularOperator Ω v τ hτ ε r a U := by
  change multiplierCommutator _ _ = _
  unfold operator angularOperator
  rw [← multiplierCommutator_sandwich]

theorem FrameCompactEdge.angularOperator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : FrameCompactEdge)
    {v t : ℝ} (hs : s.Enclosed v t) {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0)
    (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (U : OrthogonalFrame d) :
    IsTraceClass (s.angularOperator Ω v τ hτ ε r a U) := by
  rw [s.angularOperator_factor]
  exact ((s.radial.angularOperator_isTraceClass Ω hfinite hs hτ ε r a U).comp_left _).comp_right _

theorem FrameCompactEdge.angularOperator_weaklyMeasurable (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (s : FrameCompactEdge) :
    WeaklyMeasurableOperators (s.angularOperator Ω v τ hτ ε r a) :=
  ((s.left.symbol_weaklyMeasurable ε r v).mul
    (weaklyMeasurable_angularCommutator ε r a (s.kind.operator Ω τ hτ))).mul
      (s.right.symbol_weaklyMeasurable ε r v)

theorem FrameCompactEdge.angularOperator_mean_square (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (s : FrameCompactEdge) {v t T : ℝ} (hs : s.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    (∫⁻ U, hilbertSchmidtSq (s.angularOperator Ω v τ hτ ε r a U) ∂frameAverage d) ≤
      ENNReal.ofReal (s.angularSquareConstant ε L T * relativeHeatMass Ω hfinite / d) := by
  let c := ‖s.left.angular‖ ^ 2 * ‖s.right.angular‖ ^ 2
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpoint (U : OrthogonalFrame d) :
      hilbertSchmidtSq (s.angularOperator Ω v τ hτ ε r a U) ≤
        ENNReal.ofReal c * hilbertSchmidtSq (s.radial.angularOperator Ω v τ hτ ε r a U) := by
    rw [s.angularOperator_factor]
    let A := s.radial.angularOperator Ω v τ hτ ε r a U
    let M := (frameAngularSymbol ε r s.left.angular U).operator volume
    let N := (frameAngularSymbol ε r s.right.angular U).operator volume
    have hM : ‖M‖ ≤ ‖s.left.angular‖ := (frameAngularSymbol ε r s.left.angular U).norm_operator_le volume
    have hN : ‖N‖ ≤ ‖s.right.angular‖ := (frameAngularSymbol ε r s.right.angular U).norm_operator_le volume
    calc
      _ ≤ ENNReal.ofReal (‖N‖ ^ 2) *
          (ENNReal.ofReal (‖M‖ ^ 2) * hilbertSchmidtSq A) :=
        (hilbertSchmidtSq_comp_right_le (M * A) N).trans
          (mul_le_mul le_rfl (hilbertSchmidtSq_comp_le M A) zero_le zero_le)
      _ ≤ ENNReal.ofReal (‖s.right.angular‖ ^ 2) *
          (ENNReal.ofReal (‖s.left.angular‖ ^ 2) * hilbertSchmidtSq A) := by
        gcongr
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 2; dsimp only [c]; ring
  have h := lintegral_mono (μ := frameAverage d) hpoint
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have h := h.trans (mul_le_mul le_rfl
    (s.radial.angularOperator_mean_square Ω hfinite hpos hd ε r a ha hr hs ht htT hp hτ)
      zero_le zero_le)
  exact h.trans_eq (by rw [← ENNReal.ofReal_mul hc]; congr 1; unfold angularSquareConstant; dsimp only [c]; ring)

end HighDimensionalNeumannPolya
