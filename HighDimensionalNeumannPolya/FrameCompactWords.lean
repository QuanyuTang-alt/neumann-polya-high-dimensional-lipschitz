module

public import HighDimensionalNeumannPolya.FrameCompactAngularEdges
public import HighDimensionalNeumannPolya.FrameCompactWeightProducts
public import HighDimensionalNeumannPolya.ProjectionPathWords

/-!
Literal finite words with compact angular weights at both endpoints of
every kernel. Path expansion preserves those endpoints exactly.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def FrameCompactEdge.path (s : FrameCompactEdge) : List FrameRadialPathFactor :=
  [.angular s.left.angular] ++ s.radial.path.map FrameRadialPathFactor.radial ++
    [.angular s.right.angular]

def frameCompactWordPath (as : List FrameCompactEdge) : List FrameRadialPathFactor :=
  as.flatMap FrameCompactEdge.path

def frameCompactWordWeights (as : List FrameCompactEdge) : List SmoothAngularRadialWeight :=
  as.flatMap (fun s => [s.left, s.right])

variable {d : ℕ}

def frameCompactWordOperator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as : List FrameCompactEdge) (U : OrthogonalFrame d) : FreeL2 d →L[ℂ] FreeL2 d :=
  (as.map (fun s => s.operator Ω v τ hτ ε r U)).prod

theorem FrameCompactEdge.operator_factor (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (s : FrameCompactEdge) (U : OrthogonalFrame d) :
    s.operator Ω v τ hτ ε r U =
      (frameAngularSymbol ε r s.left.angular U).operator volume *
        s.radial.operator Ω v τ hτ *
          (frameAngularSymbol ε r s.right.angular U).operator volume := by
  unfold operator SmoothAngularRadialWeight.symbol SupportedRadialEdge.operator radial
  simp only [boundedSymbolMul_operator]
  rw [boundedSymbol_operator_mul_comm volume (s.left.radial.symbol v)]
  simp only [mul_assoc]

theorem FrameCompactEdge.isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : FrameCompactEdge)
    {v t : ℝ} (hs : s.Enclosed v t) {τ : ℝ≥0} (hτ : 0 < τ)
    (ε : ℝ≥0) (r : Point d) (U : OrthogonalFrame d) :
    IsTraceClass (s.operator Ω v τ hτ ε r U) := by
  rw [s.operator_factor]
  exact ((s.radial.isTraceClass Ω hfinite hs hτ).comp_left _).comp_right _

theorem FrameCompactEdge.operator_eq_path (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (s : FrameCompactEdge) (U : OrthogonalFrame d) :
    s.operator Ω v τ hτ ε r U =
      frameRadialPathOperator Ω v τ hτ ε r s.path U := by
  rw [s.operator_factor, s.radial.operator_eq_path]
  unfold path
  rw [frameRadialPathOperator_append, frameRadialPathOperator_append]
  have he : frameRadialPathOperator Ω v τ hτ ε r
      (s.radial.path.map FrameRadialPathFactor.radial) U =
        radialPathOperator Ω v τ hτ s.radial.path := by
    simp only [frameRadialPathOperator, radialPathOperator, List.map_map,
      Function.comp_def, FrameRadialPathFactor.operator]
  rw [he]
  simp only [frameRadialPathOperator, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, FrameRadialPathFactor.operator, mul_assoc]

theorem frameCompactWordOperator_append (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as bs : List FrameCompactEdge) (U : OrthogonalFrame d) :
    frameCompactWordOperator Ω v τ hτ ε r (as ++ bs) U =
      frameCompactWordOperator Ω v τ hτ ε r as U *
        frameCompactWordOperator Ω v τ hτ ε r bs U := by
  simp only [frameCompactWordOperator, List.map_append, List.prod_append]

theorem frameCompactWordOperator_eq_path (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as : List FrameCompactEdge) (U : OrthogonalFrame d) :
    frameCompactWordOperator Ω v τ hτ ε r as U =
      frameRadialPathOperator Ω v τ hτ ε r (frameCompactWordPath as) U := by
  induction as with
  | nil => rfl
  | cons s as ih =>
    change s.operator Ω v τ hτ ε r U * frameCompactWordOperator Ω v τ hτ ε r as U = _
    rw [ih, s.operator_eq_path]
    exact (frameRadialPathOperator_append Ω v hτ ε r s.path (frameCompactWordPath as) U).symm

theorem weaklyMeasurable_frameCompactWord (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d) (as : List FrameCompactEdge) :
    WeaklyMeasurableOperators (frameCompactWordOperator Ω v τ hτ ε r as) := by
  apply WeaklyMeasurableOperators.list_prod
    (fun s U => s.operator Ω v τ hτ ε r U) as
  intro s _
  exact ((s.left.symbol_weaklyMeasurable ε r v).mul
    (WeaklyMeasurableOperators.const (s.kind.operator Ω τ hτ))).mul
      (s.right.symbol_weaklyMeasurable ε r v)

def frameCompactPositionPath (ε : ℝ≥0) (r : Point d) (v T : ℝ)
    (as : List FrameCompactEdge) (U : OrthogonalFrame d) :
    List (ProjectionPathFactor (FreeL2 d)) :=
  as.flatMap (fun s => [.letter (s.left.letter ε r v T U), .projection,
    .letter (s.right.letter ε r v T U)])

theorem frameCompactPositionPath_hasProjection (ε : ℝ≥0) (r : Point d) (v T : ℝ)
    (as : List FrameCompactEdge) (hne : as ≠ []) (U : OrthogonalFrame d) :
    projectionPathHasProjection (frameCompactPositionPath ε r v T as U) = true := by
  cases as with
  | nil => exact (hne rfl).elim
  | cons s as => rfl

theorem frameCompactPositionPath_operator (Ω : Opens (Point d)) (v T : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as : List FrameCompactEdge) (hk : ∀ s ∈ as, s.kind = .position)
    (U : OrthogonalFrame d) :
    projectionPathWord (positionProjection Ω) (frameCompactPositionPath ε r v T as U) =
      frameCompactWordOperator Ω v τ hτ ε r as U := by
  induction as with
  | nil => rfl
  | cons s as ih =>
    have hs := hk s (by simp only [List.mem_cons, true_or])
    have ht := ih (fun b hb => hk b (List.mem_cons_of_mem s hb))
    change (s.left.symbol ε r v U).operator volume *
      (positionProjection Ω * ((s.right.symbol ε r v U).operator volume *
        projectionPathWord (positionProjection Ω) (frameCompactPositionPath ε r v T as U))) = _
    rw [ht]
    change _ = ((s.left.symbol ε r v U).operator volume * s.kind.operator Ω τ hτ *
      (s.right.symbol ε r v U).operator volume) * frameCompactWordOperator Ω v τ hτ ε r as U
    rw [hs]
    simp only [RadialKernelKind.operator, mul_assoc]

theorem frameCompactPositionPath_free (ε : ℝ≥0) (r : Point d) (v T : ℝ)
    (as : List FrameCompactEdge) (U : OrthogonalFrame d) :
    projectionPathFreeProduct (frameCompactPositionPath ε r v T as U) =
      (frameCompactFreeSymbol ε r v (frameCompactWordWeights as) U).operator volume := by
  rw [frameCompactFreeSymbol_operator ε r v T]
  induction as with
  | nil => rfl
  | cons s as ih =>
    change (s.left.symbol ε r v U).operator volume *
      ((s.right.symbol ε r v U).operator volume *
        projectionPathFreeProduct (frameCompactPositionPath ε r v T as U)) =
      (s.left.symbol ε r v U).operator volume *
        ((s.right.symbol ε r v U).operator volume *
          projectionFreeProduct (frameCompactLetters ε r v T (frameCompactWordWeights as) U))
    rw [ih]

theorem frameCompactPositionPath_budgets (ε : ℝ≥0) (r : Point d) (v T : ℝ)
    (as : List FrameCompactEdge) (U : OrthogonalFrame d) :
    projectionPathProductBudget (frameCompactPositionPath ε r v T as U) =
      frameCompactProductBudget (frameCompactWordWeights as) ∧
    projectionPathCommutatorBudget (frameCompactPositionPath ε r v T as U) =
      frameCompactCommutatorBudget ε T (frameCompactWordWeights as) := by
  induction as with
  | nil => exact ⟨rfl, rfl⟩
  | cons s as ih =>
    change (s.left.bound : ℝ) * (s.right.bound *
        projectionPathProductBudget (frameCompactPositionPath ε r v T as U)) =
      (s.left.bound : ℝ) * (s.right.bound * frameCompactProductBudget (frameCompactWordWeights as)) ∧
      (s.left.bound : ℝ) * (s.right.bound *
        projectionPathCommutatorBudget (frameCompactPositionPath ε r v T as U) +
        s.right.commutatorBound ε T *
          projectionPathProductBudget (frameCompactPositionPath ε r v T as U)) +
        s.left.commutatorBound ε T * (s.right.bound *
          projectionPathProductBudget (frameCompactPositionPath ε r v T as U)) =
      (s.left.bound : ℝ) * (s.right.bound *
        frameCompactCommutatorBudget ε T (frameCompactWordWeights as) +
        s.right.commutatorBound ε T * frameCompactProductBudget (frameCompactWordWeights as)) +
        s.left.commutatorBound ε T * (s.right.bound * frameCompactProductBudget (frameCompactWordWeights as))
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem frameCompactWordWeights_enclosed (as : List FrameCompactEdge) {v t : ℝ}
    (hs : ∀ s ∈ as, s.Enclosed v t) :
    ∀ w ∈ frameCompactWordWeights as, v + w.radial.radius ≤ t := by
  intro w hw
  obtain ⟨s, hsm, hw⟩ := List.mem_flatMap.mp hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hs s hsm).1
  · exact (hs s hsm).2

theorem frameCompactPositionPath_controlled (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (as : List FrameCompactEdge) {v t T : ℝ} (hs : ∀ s ∈ as, s.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    (U : OrthogonalFrame d) :
    ∀ u ∈ frameCompactPositionPath ε r v T as U,
      ProjectionPathControlled (positionProjection Ω) (relativeHeatMass Ω hfinite) u := by
  intro u hu
  obtain ⟨s, hsm, hu⟩ := List.mem_flatMap.mp hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl
  · exact s.left.letter_controlled Ω hfinite hpos hd ε r hr (hs s hsm).1 ht htT hp U
  · trivial
  · exact s.right.letter_controlled Ω hfinite hpos hd ε r hr (hs s hsm).2 ht htT hp U

end HighDimensionalNeumannPolya
