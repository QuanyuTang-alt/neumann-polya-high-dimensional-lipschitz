module

public import HighDimensionalNeumannPolya.SourceRadialWordTrace
public import HighDimensionalNeumannPolya.RandomHilbertSchmidtPairing

/-!
Actual finite paths with any number of frame-dependent angular
multipliers. A compact damped factor retains its Hilbert--Schmidt
bound inside such a path, with constants independent of the frame.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

inductive FrameRadialPathFactor
  | radial (s : RadialPathFactor)
  | angular (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)

variable {d : ℕ}

def FrameRadialPathFactor.operator (Ω : Opens (Point d)) (v : ℝ) (τ : ℝ≥0)
    (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d) (U : OrthogonalFrame d) :
    FrameRadialPathFactor → FreeL2 d →L[ℂ] FreeL2 d
  | .radial s => s.operator Ω v τ hτ
  | .angular a => (frameAngularSymbol ε r a U).operator volume

def FrameRadialPathFactor.budget (τ : ℝ≥0) : FrameRadialPathFactor → ℝ
  | .radial s => s.budget τ
  | .angular a => ‖a‖

theorem FrameRadialPathFactor.budget_nonneg (τ : ℝ≥0) (s : FrameRadialPathFactor) :
    0 ≤ s.budget τ := by
  cases s with
  | radial s => exact s.budget_nonneg τ
  | angular a => exact norm_nonneg a

theorem FrameRadialPathFactor.operator_norm_le (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d) (U : OrthogonalFrame d)
    (s : FrameRadialPathFactor) :
    ‖s.operator Ω v τ hτ ε r U‖ ≤ s.budget τ := by
  cases s with
  | radial s => exact s.operator_norm_le Ω v hτ
  | angular a => exact (frameAngularSymbol ε r a U).norm_operator_le volume

def frameRadialPathOperator (Ω : Opens (Point d)) (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (ε : ℝ≥0) (r : Point d) (as : List FrameRadialPathFactor) (U : OrthogonalFrame d) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (as.map (FrameRadialPathFactor.operator Ω v τ hτ ε r U)).prod

def frameRadialPathBudget (τ : ℝ≥0) (as : List FrameRadialPathFactor) : ℝ :=
  (as.map (FrameRadialPathFactor.budget τ)).prod

theorem frameRadialPathBudget_nonneg (τ : ℝ≥0) (as : List FrameRadialPathFactor) :
    0 ≤ frameRadialPathBudget τ as :=
  List.prod_nonneg (by
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact s.budget_nonneg τ)

theorem frameRadialPathOperator_norm_le (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d) (as : List FrameRadialPathFactor)
    (U : OrthogonalFrame d) :
    ‖frameRadialPathOperator Ω v τ hτ ε r as U‖ ≤ frameRadialPathBudget τ as := by
  induction as with
  | nil =>
    change ‖(1 : FreeL2 d →L[ℂ] FreeL2 d)‖ ≤ 1
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (by intro f; change ‖f‖ ≤ 1 * ‖f‖; rw [one_mul])
  | cons s as ih =>
    exact (norm_mul_le _ _).trans (mul_le_mul
      (s.operator_norm_le Ω v hτ ε r U) ih (norm_nonneg _) (s.budget_nonneg τ))

theorem weaklyMeasurable_frameRadialPath (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d) (as : List FrameRadialPathFactor) :
    WeaklyMeasurableOperators (frameRadialPathOperator Ω v τ hτ ε r as) := by
  apply WeaklyMeasurableOperators.list_prod
    (fun s U => s.operator Ω v τ hτ ε r U) as
  intro s _
  cases s with
  | radial s => exact WeaklyMeasurableOperators.const _
  | angular a => exact weaklyMeasurable_frameAngularSymbol ε r a

theorem frameRadialPathOperator_append (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as bs : List FrameRadialPathFactor) (U : OrthogonalFrame d) :
    frameRadialPathOperator Ω v τ hτ ε r (as ++ bs) U =
      frameRadialPathOperator Ω v τ hτ ε r as U *
        frameRadialPathOperator Ω v τ hτ ε r bs U := by
  simp only [frameRadialPathOperator, List.map_append, List.prod_append]

theorem frameRadialDampedPath_hilbertSchmidt_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w : CompactRadialProfile) (as bs : List FrameRadialPathFactor)
    (ε : ℝ≥0) (r : Point d) (U : OrthogonalFrame d) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let Y := frameRadialPathOperator Ω v τ hτ ε r as U
    let Z := frameRadialPathOperator Ω v τ hτ ε r bs U
    let S := radialDampedOperator Ω v z w τ hτ
    IsHilbertSchmidt (Y * S * Z) ∧
      hilbertSchmidtNorm (Y * S * Z) ≤
        frameRadialPathBudget τ as * frameRadialPathBudget τ bs *
          Real.sqrt (radialDampedSquareConstant T z w) *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  let Y := frameRadialPathOperator Ω v τ hτ ε r as U
  let Z := frameRadialPathOperator Ω v τ hτ ε r bs U
  let S := radialDampedOperator Ω v z w τ hτ
  have hS := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w hz hw ht htT hp hτ
  have hYS : IsHilbertSchmidt (Y * S) := hS.1.comp_left Y
  refine ⟨hYS.comp_right Z, ?_⟩
  have h := (hilbertSchmidtNorm_comp_right_le hYS Z).trans
    (mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_comp_left_le hS.1 Y) (norm_nonneg Z))
  change hilbertSchmidtNorm (Y * S * Z) ≤ _ at h
  apply h.trans
  have hb := mul_le_mul (mul_le_mul (frameRadialPathOperator_norm_le Ω v hτ ε r bs U)
    (frameRadialPathOperator_norm_le Ω v hτ ε r as U) (norm_nonneg _)
      (frameRadialPathBudget_nonneg τ bs)) hS.2 (hilbertSchmidtNorm_nonneg _)
        (mul_nonneg (frameRadialPathBudget_nonneg τ bs) (frameRadialPathBudget_nonneg τ as))
  calc
    _ = ‖Z‖ * ‖Y‖ * hilbertSchmidtNorm S := by ring
    _ ≤ frameRadialPathBudget τ bs * frameRadialPathBudget τ as *
      (Real.sqrt (radialDampedSquareConstant T z w) *
        Real.sqrt (relativeHeatMass Ω hfinite)) := hb
    _ = _ := by ring

end HighDimensionalNeumannPolya
