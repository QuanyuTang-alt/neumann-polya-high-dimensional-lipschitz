module

public import HighDimensionalNeumannPolya.FrameRadialPaths

/-!
Actual angular commutator insertions paired with a complementary path
that contains a supported damped factor. Any finite number of other
angular multipliers is allowed in the prefix and suffix.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def RadialKernelKind.angularOrder : RadialKernelKind → ℕ
  | .position => 1
  | .damped => 3

def SupportedRadialEdge.angularConstant (ε L : ℝ≥0) (T : ℝ)
    (s : SupportedRadialEdge) : ℝ :=
  angularEdgeHeatConstant ε 0 L s.left.bound s.right.bound T s.kind.angularOrder

variable {d : ℕ}

def SupportedRadialEdge.angularOperator (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (s : SupportedRadialEdge)
    (U : OrthogonalFrame d) : FreeL2 d →L[ℂ] FreeL2 d :=
  (s.left.symbol v).operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) (s.kind.operator Ω τ hτ) *
      (s.right.symbol v).operator volume

theorem SupportedRadialEdge.angularOperator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : SupportedRadialEdge) {v t : ℝ}
    (hs : s.Enclosed v t) {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (U : OrthogonalFrame d) :
    IsTraceClass (s.angularOperator Ω v τ hτ ε r a U) := by
  unfold angularOperator
  rw [← s.symbol_commutator Ω v hτ]
  exact (multiplierCommutator_trace_zero _ (s.isTraceClass Ω hfinite hs hτ)).1

theorem SupportedRadialEdge.angularOperator_weaklyMeasurable (Ω : Opens (Point d))
    (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (s : SupportedRadialEdge) :
    WeaklyMeasurableOperators (s.angularOperator Ω v τ hτ ε r a) :=
  ((WeaklyMeasurableOperators.const ((s.left.symbol v).operator volume)).mul
    (weaklyMeasurable_angularCommutator ε r a (s.kind.operator Ω τ hτ))).mul
      (WeaklyMeasurableOperators.const ((s.right.symbol v).operator volume))

theorem SupportedRadialEdge.angularOperator_mean_square (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (s : SupportedRadialEdge) {v t T : ℝ} (hs : s.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    (∫⁻ U, hilbertSchmidtSq (s.angularOperator Ω v τ hτ ε r a U) ∂frameAverage d) ≤
      ENNReal.ofReal (s.angularConstant ε L T * relativeHeatMass Ω hfinite / d) := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hl := s.left.symbol_frozenSupported (d := d) (s.left.physical_supported hs.1)
  have hw := s.right.symbol_frozenSupported (d := d) (s.right.physical_supported hs.2)
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  unfold angularOperator
  cases hk : s.kind with
  | position =>
    simp only [RadialKernelKind.operator]
    have h := averaged_position_angular_edge_heat_le Ω hfinite hpos hd ε 0 r a ha hr
      ht htT hp' (s.left.symbol v) (s.right.symbol v) hl hw e he
    simp only [← ContinuousLinearMap.mul_def, ← mul_assoc] at h
    exact h.trans_eq (by
      congr 1
      unfold angularConstant
      simp only [hk, RadialKernelKind.angularOrder, angularEdgeHeatConstant,
        CompactRadialProfile.symbol, radialWeightSymbol]
      ring)
  | damped =>
    simp only [RadialKernelKind.operator]
    have h := averaged_damped_position_angular_edge_heat_le Ω hfinite hpos hd ε 0 r a ha hr
      ht htT hp' hτ (s.left.symbol v) (s.right.symbol v) hl hw e he
    simp only [← ContinuousLinearMap.mul_def, ← mul_assoc] at h
    exact h.trans_eq (by
      congr 1
      unfold angularConstant
      simp only [hk, RadialKernelKind.angularOrder, angularEdgeHeatConstant,
        CompactRadialProfile.symbol, radialWeightSymbol]
      ring)

theorem frameRadialAngular_dampedPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (s : SupportedRadialEdge) (x y : CompactRadialProfile)
    (as bs : List FrameRadialPathFactor) {v t T : ℝ}
    (hs : s.Enclosed v t) (hx : v + x.radius ≤ t) (hy : v + y.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let E := s.angularOperator Ω v τ hτ ε r a
    let J := fun U : OrthogonalFrame d =>
      frameRadialPathOperator Ω v τ hτ ε r as U * radialDampedOperator Ω v x y τ hτ *
        frameRadialPathOperator Ω v τ hτ ε r bs U
    (∀ U, IsTraceClass (E U * J U)) ∧
      Integrable (fun U => operatorTrace (E U * J U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (E U * J U)‖ ∂frameAverage d) ≤
        frameRadialPathBudget τ as * frameRadialPathBudget τ bs *
          Real.sqrt (radialDampedSquareConstant T x y) *
            Real.sqrt (s.angularConstant ε L T) * relativeHeatMass Ω hfinite / Real.sqrt d := by
  let E := s.angularOperator Ω v τ hτ ε r a
  let J := fun U : OrthogonalFrame d =>
    frameRadialPathOperator Ω v τ hτ ε r as U * radialDampedOperator Ω v x y τ hτ *
      frameRadialPathOperator Ω v τ hτ ε r bs U
  let c := frameRadialPathBudget τ as * frameRadialPathBudget τ bs *
    Real.sqrt (radialDampedSquareConstant T x y)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg
    (frameRadialPathBudget_nonneg τ as) (frameRadialPathBudget_nonneg τ bs)) (Real.sqrt_nonneg _)
  have hJ (U : OrthogonalFrame d) : IsHilbertSchmidt (J U) ∧
      hilbertSchmidtNorm (J U) ≤ c * Real.sqrt (relativeHeatMass Ω hfinite) :=
    frameRadialDampedPath_hilbertSchmidt_le Ω hfinite hpos hd x y as bs ε r U hx hy ht htT hp hτ
  have hmJ : WeaklyMeasurableOperators J :=
    ((weaklyMeasurable_frameRadialPath Ω v hτ ε r as).mul
      (WeaklyMeasurableOperators.const (radialDampedOperator Ω v x y τ hτ))).mul
        (weaklyMeasurable_frameRadialPath Ω v hτ ε r bs)
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hsquare := probability_hilbertSchmidtSq_le_of_norm (frameAverage d) J
    (fun U => (hJ U).1) hc hB (fun U => (hJ U).2)
  have h := random_hilbertSchmidt_pairing_rate (frameAverage d) E J
    (fun _ => 1) (fun _ => 1)
    (s.angularOperator_weaklyMeasurable Ω v hτ ε r a) hmJ
    (WeaklyMeasurableOperators.const 1) (WeaklyMeasurableOperators.const 1)
    (angularEdgeHeatConstant_nonneg ε 0 L s.left.bound s.right.bound T s.kind.angularOrder)
    (sq_nonneg c) hB (by exact_mod_cast (by omega : 0 < d)) zero_le_one zero_le_one
    (s.angularOperator_mean_square Ω hfinite hpos hd ε r a ha hr hs ht htT hp hτ)
    hsquare (by intro U; exact ContinuousLinearMap.norm_id_le) (by intro U; exact ContinuousLinearMap.norm_id_le)
  simp only [mul_one, one_mul, Real.sqrt_sq hc] at h
  refine ⟨fun U => (s.angularOperator_isTraceClass Ω hfinite hs hτ ε r a U).comp_right (J U),
    h.2.1, h.2.2.trans_eq ?_⟩
  dsimp only [c, SupportedRadialEdge.angularConstant]
  ring

theorem uniform_frameRadialAngular_dampedPaths {T : ℝ} :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ,
          ∀ ε : ℝ≥0, ∀ r : Point d,
            ∀ a : BoundedContinuousFunction (ℝ × ℝ) ℝ, ∀ L : ℝ≥0,
              LipschitzWith L a → (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                ∀ s : SupportedRadialEdge, ∀ x y : CompactRadialProfile,
                  s.Enclosed v t → v + x.radius ≤ t → v + y.radius ≤ t →
                    ∀ as bs : List FrameRadialPathFactor, ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                      let E := s.angularOperator Ω v τ hτ ε r a
                      let J := fun U : OrthogonalFrame d =>
                        frameRadialPathOperator Ω v τ hτ ε r as U *
                          radialDampedOperator Ω v x y τ hτ *
                            frameRadialPathOperator Ω v τ hτ ε r bs U
                      Integrable (fun U => operatorTrace (E U * J U)) (frameAverage d) ∧
                        (∫ U, ‖operatorTrace (E U * J U)‖ ∂frameAverage d) ≤
                          frameRadialPathBudget τ as * frameRadialPathBudget τ bs *
                            Real.sqrt (radialDampedSquareConstant T x y) *
                              Real.sqrt (s.angularConstant ε L T) *
                                relativeHeatMass Ω hfinite / Real.sqrt d := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v ε r a L ha hr s x y hs hx hy as bs τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  exact (frameRadialAngular_dampedPath_trace_le Ω hfinite hpos hd4 ε r a ha hr s x y as bs
    hs hx hy ht htT hp hτ).2

end HighDimensionalNeumannPolya
