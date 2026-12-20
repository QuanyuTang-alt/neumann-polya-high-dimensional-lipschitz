module

public import HighDimensionalNeumannPolya.SmallMultiplierCompactDampedPath

/-! Actual compact paths with two damped kernels and a small mark in either arc. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def compactFrameWordBudget (τ : ℝ≥0) (as : List FrameCompactEdge) : ℝ :=
  frameRadialPathBudget τ (frameCompactWordPath as)

def smallCompactTwoDampedConstant (τ : ℝ≥0) (T : ℝ) (s q : FrameCompactEdge)
    (as bs cs : List FrameCompactEdge) : ℝ :=
  compactFrameWordBudget τ as * compactFrameWordBudget τ bs * compactFrameWordBudget τ cs *
    s.dampedNormConstant T * q.dampedNormConstant T

theorem compactFrameWordBudget_nonneg (τ : ℝ≥0) (as : List FrameCompactEdge) :
    0 ≤ compactFrameWordBudget τ as := frameRadialPathBudget_nonneg τ _

theorem smallCompactTwoDampedConstant_nonneg (τ : ℝ≥0) (T : ℝ) (s q : FrameCompactEdge)
    (as bs cs : List FrameCompactEdge) : 0 ≤ smallCompactTwoDampedConstant τ T s q as bs cs :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (compactFrameWordBudget_nonneg τ as)
    (compactFrameWordBudget_nonneg τ bs)) (compactFrameWordBudget_nonneg τ cs))
      (s.dampedNormConstant_nonneg T)) (q.dampedNormConstant_nonneg T)

variable {d : ℕ}

theorem compactFrameWordOperator_norm_le (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as : List FrameCompactEdge) (U : OrthogonalFrame d) :
    ‖frameCompactWordOperator Ω v τ hτ ε r as U‖ ≤ compactFrameWordBudget τ as := by
  rw [frameCompactWordOperator_eq_path]
  exact frameRadialPathOperator_norm_le Ω v hτ ε r _ U

theorem smallMultiplier_compactFrameWord_norm_le (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as bs : List FrameCompactEdge) (U : OrthogonalFrame d)
    {η : ℝ} (hη : 0 ≤ η) (M : FreeL2 d →L[ℂ] FreeL2 d) (hnM : ‖M‖ ≤ η) :
    ‖frameCompactWordOperator Ω v τ hτ ε r as U * M *
      frameCompactWordOperator Ω v τ hτ ε r bs U‖ ≤
        η * (compactFrameWordBudget τ as * compactFrameWordBudget τ bs) := by
  apply (norm_mul_le _ _).trans
  exact (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul
      (compactFrameWordOperator_norm_le Ω v hτ ε r as U) hnM (norm_nonneg _)
        (compactFrameWordBudget_nonneg τ as)))
    (compactFrameWordOperator_norm_le Ω v hτ ε r bs U) (norm_nonneg _)
      (mul_nonneg (compactFrameWordBudget_nonneg τ as) hη)).trans_eq (by ring)

theorem smallMultiplier_compactTwoDampedLeft_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d) (s q : FrameCompactEdge)
    (hs : s.kind = .damped) (hq : q.kind = .damped) (as bs cs : List FrameCompactEdge)
    {η : ℝ} (hη : 0 ≤ η) (M : FreeL2 d →L[ℂ] FreeL2 d) (hnM : ‖M‖ ≤ η)
    {v t T : ℝ} (hse : s.Enclosed v t) (hqe : q.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) (U : OrthogonalFrame d) :
    let A := frameCompactWordOperator Ω v τ hτ ε r as U
    let B := frameCompactWordOperator Ω v τ hτ ε r bs U
    let D := frameCompactWordOperator Ω v τ hτ ε r cs U
    let S := s.operator Ω v τ hτ ε r U
    let Q := q.operator Ω v τ hτ ε r U
    IsTraceClass (S * (A * M * B) * Q * D) ∧
      ‖operatorTrace (S * (A * M * B) * Q * D)‖ ≤
        η * smallCompactTwoDampedConstant τ T s q as bs cs * relativeHeatMass Ω hfinite := by
  have hS := s.damped_hilbertSchmidtNorm_le Ω hfinite hpos hd ε r hs hse ht htT hp hτ U
  have hQ := q.damped_hilbertSchmidtNorm_le Ω hfinite hpos hd ε r hq hqe ht htT hp hτ U
  have h := twoPositionFactors_relativeTrace_le hS.1 hQ.1
    (frameCompactWordOperator Ω v τ hτ ε r as U * M *
      frameCompactWordOperator Ω v τ hτ ε r bs U)
    (frameCompactWordOperator Ω v τ hτ ε r cs U)
    (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (s.dampedNormConstant_nonneg T) (q.dampedNormConstant_nonneg T) hS.2 hQ.2
  refine ⟨h.1, h.2.trans ?_⟩
  have hn := mul_le_mul
    (smallMultiplier_compactFrameWord_norm_le Ω v hτ ε r as bs U hη M hnM)
    (compactFrameWordOperator_norm_le Ω v hτ ε r cs U) (norm_nonneg _)
    (mul_nonneg hη (mul_nonneg (compactFrameWordBudget_nonneg τ as) (compactFrameWordBudget_nonneg τ bs)))
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (s.dampedNormConstant_nonneg T))
      (q.dampedNormConstant_nonneg T)) (relativeHeatMass_nonneg Ω hfinite hpos hd)).trans_eq
        (by dsimp only [smallCompactTwoDampedConstant]; ring)

theorem smallMultiplier_compactTwoDampedRight_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d) (s q : FrameCompactEdge)
    (hs : s.kind = .damped) (hq : q.kind = .damped) (as bs cs : List FrameCompactEdge)
    {η : ℝ} (hη : 0 ≤ η) (M : FreeL2 d →L[ℂ] FreeL2 d) (hnM : ‖M‖ ≤ η)
    {v t T : ℝ} (hse : s.Enclosed v t) (hqe : q.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) (U : OrthogonalFrame d) :
    let A := frameCompactWordOperator Ω v τ hτ ε r as U
    let B := frameCompactWordOperator Ω v τ hτ ε r bs U
    let D := frameCompactWordOperator Ω v τ hτ ε r cs U
    let S := s.operator Ω v τ hτ ε r U
    let Q := q.operator Ω v τ hτ ε r U
    IsTraceClass (S * A * Q * (B * M * D)) ∧
      ‖operatorTrace (S * A * Q * (B * M * D))‖ ≤
        η * smallCompactTwoDampedConstant τ T s q as bs cs * relativeHeatMass Ω hfinite := by
  have hS := s.damped_hilbertSchmidtNorm_le Ω hfinite hpos hd ε r hs hse ht htT hp hτ U
  have hQ := q.damped_hilbertSchmidtNorm_le Ω hfinite hpos hd ε r hq hqe ht htT hp hτ U
  have h := twoPositionFactors_relativeTrace_le hS.1 hQ.1
    (frameCompactWordOperator Ω v τ hτ ε r as U)
    (frameCompactWordOperator Ω v τ hτ ε r bs U * M *
      frameCompactWordOperator Ω v τ hτ ε r cs U)
    (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (s.dampedNormConstant_nonneg T) (q.dampedNormConstant_nonneg T) hS.2 hQ.2
  refine ⟨h.1, h.2.trans ?_⟩
  have hn := mul_le_mul (compactFrameWordOperator_norm_le Ω v hτ ε r as U)
    (smallMultiplier_compactFrameWord_norm_le Ω v hτ ε r bs cs U hη M hnM) (norm_nonneg _)
      (compactFrameWordBudget_nonneg τ as)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (s.dampedNormConstant_nonneg T))
      (q.dampedNormConstant_nonneg T)) (relativeHeatMass_nonneg Ω hfinite hpos hd)).trans_eq
        (by dsimp only [smallCompactTwoDampedConstant]; ring)

end HighDimensionalNeumannPolya
