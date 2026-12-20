module

public import HighDimensionalNeumannPolya.RadialMixedWords
public import HighDimensionalNeumannPolya.AngularWeakTrace

/-!
Actual angular edges against arbitrary fixed Hilbert--Schmidt paths.
Both position and damped channels have measurable, integrable traces
and the source's B / sqrt(d) rate. No complementary kernel is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem radialPositionAngular_pairing_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    (J : FreeL2 d →L[ℂ] FreeL2 d) (hJ : IsHilbertSchmidt J)
    {C : ℝ} (hC : 0 ≤ C)
    (hnJ : hilbertSchmidtNorm J ≤ C * Real.sqrt (relativeHeatMass Ω hfinite)) :
    let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω) *
        (w.symbol v).operator volume
    (∀ᵐ U ∂frameAverage d, IsTraceClass (J * E U)) ∧
      Integrable (fun U => operatorTrace (J * E U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (J * E U)‖ ∂frameAverage d) ≤
        C * Real.sqrt (angularEdgeHeatConstant ε 0 L z.bound w.bound T 1) *
          relativeHeatMass Ω hfinite / Real.sqrt d := by
  let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω) *
      (w.symbol v).operator volume
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hsz : ∀ ξ : Point d, frozenXSymbol 0 ((d : ℝ) / 2) t ξ < 0 → (z.symbol v).symbol ξ = 0 := by
    intro ξ hξ
    exact z.symbol_supported hz ξ (by simpa only [frozenXSymbol_zero_eq_shellX] using hξ)
  have hsw : ∀ ξ : Point d, frozenXSymbol 0 ((d : ℝ) / 2) t ξ < 0 → (w.symbol v).symbol ξ = 0 := by
    intro ξ hξ
    exact w.symbol_supported hw ξ (by simpa only [frozenXSymbol_zero_eq_shellX] using hξ)
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  have h := averaged_position_angular_edge_norm_rate Ω hfinite hpos hd
    ε 0 r a ha hr ht htT hp' (z.symbol v) (w.symbol v) hsz hsw e he
  simp only [← ContinuousLinearMap.mul_def] at h
  have hm : ∀ f g : FreeL2 d, Measurable (fun U => ⟪f, E U g⟫_ℂ) :=
    measurable_angularSandwich_inner ε r a _ _ _
  have hi := averaged_hilbertSchmidt_trace_pairing_le (frameAverage d) E hm h.1 h.2.1
    J hJ (relativeHeatMass_nonneg Ω hfinite hpos hd) hC hnJ h.2.2
  refine ⟨?_, hi.1, hi.2⟩
  filter_upwards [h.1] with U hU
  exact hilbertSchmidt_mul_isTraceClass hJ hU

theorem radialDampedAngular_pairing_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ)
    (J : FreeL2 d →L[ℂ] FreeL2 d) (hJ : IsHilbertSchmidt J)
    {C : ℝ} (hC : 0 ≤ C)
    (hnJ : hilbertSchmidtNorm J ≤ C * Real.sqrt (relativeHeatMass Ω hfinite)) :
    let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (dampedPositionOperator Ω τ hτ) *
        (w.symbol v).operator volume
    (∀ᵐ U ∂frameAverage d, IsTraceClass (J * E U)) ∧
      Integrable (fun U => operatorTrace (J * E U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (J * E U)‖ ∂frameAverage d) ≤
        C * Real.sqrt (angularEdgeHeatConstant ε 0 L z.bound w.bound T 3) *
          relativeHeatMass Ω hfinite / Real.sqrt d := by
  let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) (dampedPositionOperator Ω τ hτ) *
      (w.symbol v).operator volume
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hsz : ∀ ξ : Point d, frozenXSymbol 0 ((d : ℝ) / 2) t ξ < 0 → (z.symbol v).symbol ξ = 0 := by
    intro ξ hξ
    exact z.symbol_supported hz ξ (by simpa only [frozenXSymbol_zero_eq_shellX] using hξ)
  have hsw : ∀ ξ : Point d, frozenXSymbol 0 ((d : ℝ) / 2) t ξ < 0 → (w.symbol v).symbol ξ = 0 := by
    intro ξ hξ
    exact w.symbol_supported hw ξ (by simpa only [frozenXSymbol_zero_eq_shellX] using hξ)
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  have h := averaged_damped_position_angular_edge_norm_rate Ω hfinite hpos hd
    ε 0 r a ha hr ht htT hp' hτ (z.symbol v) (w.symbol v) hsz hsw e he
  simp only [← ContinuousLinearMap.mul_def] at h
  have hm : ∀ f g : FreeL2 d, Measurable (fun U => ⟪f, E U g⟫_ℂ) :=
    measurable_angularSandwich_inner ε r a _ _ _
  have hi := averaged_hilbertSchmidt_trace_pairing_le (frameAverage d) E hm h.1 h.2.1
    J hJ (relativeHeatMass_nonneg Ω hfinite hpos hd) hC hnJ h.2.2
  refine ⟨?_, hi.1, hi.2⟩
  filter_upwards [h.1] with U hU
  exact hilbertSchmidt_mul_isTraceClass hJ hU

theorem radialPositionAngular_dampedPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z w x y : CompactRadialProfile) (us vs : List RadialPathFactor) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hx : v + x.radius ≤ t) (hy : v + y.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let J := radialPathOperator Ω v τ hτ us * radialDampedOperator Ω v x y τ hτ *
      radialPathOperator Ω v τ hτ vs
    let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω) *
        (w.symbol v).operator volume
    (∀ᵐ U ∂frameAverage d, IsTraceClass (J * E U)) ∧
      Integrable (fun U => operatorTrace (J * E U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (J * E U)‖ ∂frameAverage d) ≤
        (radialPathBudget τ us * radialPathBudget τ vs *
          Real.sqrt (radialDampedSquareConstant T x y)) *
            Real.sqrt (angularEdgeHeatConstant ε 0 L z.bound w.bound T 1) *
              relativeHeatMass Ω hfinite / Real.sqrt d := by
  have hJ := radialDamped_path_hilbertSchmidt_le Ω hfinite hpos hd x y us vs hx hy ht htT hp hτ
  exact radialPositionAngular_pairing_trace_le Ω hfinite hpos hd ε r a ha hr z w hz hw ht htT hp
    _ hJ.1 (mul_nonneg (mul_nonneg (radialPathBudget_nonneg τ us)
      (radialPathBudget_nonneg τ vs)) (Real.sqrt_nonneg _)) hJ.2

end HighDimensionalNeumannPolya
