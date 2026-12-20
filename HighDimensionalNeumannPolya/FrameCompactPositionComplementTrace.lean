module

public import HighDimensionalNeumannPolya.FrameCompactWords
public import HighDimensionalNeumannPolya.FrameCompactEdgeProjectionTrace

/-!
Same-frame angular insertions against a literal finite word of position
kernels. Every left and right endpoint remains in the complementary
path; the path reduction also covers adjacent compact multipliers.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem frameCompactEdge_positionComplement_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (as : List FrameCompactEdge) (hne : as ≠ [])
    (hk : ∀ s ∈ as, s.kind = .position) (s : FrameCompactEdge) {v t T : ℝ}
    (hs : s.Enclosed v t) (has : ∀ b ∈ as, b.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    let Y := frameCompactWordOperator Ω v τ hτ ε r as
    let E := s.angularOperator Ω v τ hτ ε r a
    (∀ U, IsTraceClass (E U * Y U)) ∧
      Integrable (fun U => operatorTrace (E U * Y U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (E U * Y U)‖ ∂frameAverage d) ≤
        frameCompactEdgeProjectionConstant ε L T (frameCompactWordWeights as) s *
          relativeHeatMass Ω hfinite / Real.sqrt d := by
  let us := frameCompactWordWeights as
  let P := positionProjection Ω
  let Y := frameCompactWordOperator Ω v τ hτ ε r as
  let M := fun U : OrthogonalFrame d => (frameCompactFreeSymbol ε r v us U).operator volume
  let E := s.angularOperator Ω v τ hτ ε r a
  let R := fun U : OrthogonalFrame d => Y U - P * M U
  let m := fun U : OrthogonalFrame d =>
    boundedSymbolMul (frameCompactFreeSymbol ε r v us U) (s.left.symbol ε r v U)
  let n := fun U : OrthogonalFrame d => s.right.symbol ε r v U
  let Z := fun U : OrthogonalFrame d => (m U).operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) (s.kind.operator Ω τ hτ) *
      (n U).operator volume * P
  let B := relativeHeatMass Ω hfinite
  let b := frameCompactProductBudget us
  let C := frameCompactCommutatorBudget ε T us
  let Cm := b * (s.left.commutatorBound ε T : ℝ) + (s.left.bound : ℝ) * C
  have hus : ∀ u ∈ us, v + u.radial.radius ≤ t := frameCompactWordWeights_enclosed as has
  have hB : 0 ≤ B := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hb : 0 ≤ b := frameCompactProductBudget_nonneg us
  have hC : 0 ≤ C := frameCompactCommutatorBudget_nonneg ε T us
  have h4C : 0 ≤ 4 * C := mul_nonneg (by norm_num) hC
  have hCm : 0 ≤ Cm := add_nonneg (mul_nonneg hb (s.left.commutatorBound ε T).coe_nonneg)
    (mul_nonneg s.left.bound.coe_nonneg hC)
  have hred (U : OrthogonalFrame d) :=
    frameCompactProjectionWord_reduction Ω hfinite hpos hd ε r hr ht htT hp us hus U
  have hl (U : OrthogonalFrame d) := s.left.letter_controlled Ω hfinite hpos hd ε r hr hs.1 ht htT hp U
  have hn (U : OrthogonalFrame d) := s.right.letter_controlled Ω hfinite hpos hd ε r hr hs.2 ht htT hp U
  have hnM (U : OrthogonalFrame d) : ‖M U‖ ≤ b := (hred U).1
  have hMcomm (U : OrthogonalFrame d) : IsHilbertSchmidt (M U * P - P * M U) := (hred U).2.1
  have hnMcomm (U : OrthogonalFrame d) :
      hilbertSchmidtNorm (M U * P - P * M U) ≤ C * Real.sqrt B := (hred U).2.2.1
  have hpath (U : OrthogonalFrame d) :=
    projectionPathDefect_estimates P (positionProjection_idempotent Ω)
      (norm_positionProjection_le Ω) (frameCompactPositionPath ε r v T as U)
      (frameCompactPositionPath_controlled Ω hfinite hpos hd ε r hr as has ht htT hp U)
      (frameCompactPositionPath_hasProjection ε r v T as hne U)
  have heR (U : OrthogonalFrame d) :
      projectionPathDefect P (frameCompactPositionPath ε r v T as U) = R U := by
    unfold projectionPathDefect
    rw [frameCompactPositionPath_operator Ω v T hτ ε r as hk U,
      frameCompactPositionPath_free ε r v T as U]
  have hR (U : OrthogonalFrame d) : IsHilbertSchmidt (R U) := heR U ▸ (hpath U).1
  have hnR (U : OrthogonalFrame d) : hilbertSchmidtNorm (R U) ≤ 4 * C * Real.sqrt B := by
    have h := (hpath U).2
    rw [heR, (frameCompactPositionPath_budgets ε r v T as U).2] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) (Real.sqrt_nonneg _))
  have hmR : WeaklyMeasurableOperators R :=
    (weaklyMeasurable_frameCompactWord Ω v hτ ε r as).sub
      ((WeaklyMeasurableOperators.const P).mul (weaklyMeasurable_frameCompactFreeSymbol ε r v us))
  have hmm : WeaklyMeasurableOperators (fun U => (m U).operator volume) := by
    simp only [m, boundedSymbolMul_operator]
    exact (weaklyMeasurable_frameCompactFreeSymbol ε r v us).mul
      (s.left.symbol_weaklyMeasurable ε r v)
  have hmn : WeaklyMeasurableOperators (fun U => (n U).operator volume) :=
    s.right.symbol_weaklyMeasurable ε r v
  have hsm : ∀ U ξ, shellX d t ξ < 0 → (m U).symbol ξ = 0 := by
    intro U ξ hξ
    change _ * (s.left.symbol ε r v U).symbol ξ = 0
    rw [s.left.symbol_supported ε r hs.1 U ξ hξ, mul_zero]
  have hnm (U : OrthogonalFrame d) : ‖(m U).operator volume‖ ≤ b * s.left.bound := by
    simp only [m, boundedSymbolMul_operator]
    exact (norm_mul_le _ _).trans (mul_le_mul (hnM U) (hl U).1 (norm_nonneg _) hb)
  have hmcomm (U : OrthogonalFrame d) : IsHilbertSchmidt (positionCommutator Ω (m U)) ∧
      hilbertSchmidtNorm (positionCommutator Ω (m U)) ≤ Cm * Real.sqrt B := by
    have he : positionCommutator Ω (m U) =
        M U * ((s.left.symbol ε r v U).operator volume * P - P * (s.left.symbol ε r v U).operator volume) +
          (M U * P - P * M U) * (s.left.symbol ε r v U).operator volume := by
      simp only [positionCommutator, m, boundedSymbolMul_operator]
      exact projection_product_commutator P (M U) _
    rw [he]
    have h₁ := (hl U).2.1.comp_left (M U)
    have h₂ := (hMcomm U).comp_right ((s.left.symbol ε r v U).operator volume)
    refine ⟨h₁.add h₂, (hilbertSchmidtNorm_add_le h₁ h₂).trans ?_⟩
    have hn₁ := (hilbertSchmidtNorm_comp_left_le (hl U).2.1 (M U)).trans
      (mul_le_mul (hnM U) (hl U).2.2 (hilbertSchmidtNorm_nonneg _) hb)
    have hn₂ := (hilbertSchmidtNorm_comp_right_le (hMcomm U) ((s.left.symbol ε r v U).operator volume)).trans
      (mul_le_mul (hl U).1 (hnMcomm U) (hilbertSchmidtNorm_nonneg _) s.left.bound.coe_nonneg)
    exact (add_le_add hn₁ hn₂).trans_eq (by
      change b * ((s.left.commutatorBound ε T : ℝ) * Real.sqrt B) +
        (s.left.bound : ℝ) * (C * Real.sqrt B) = Cm * Real.sqrt B
      dsimp only [Cm]; ring)
  have hedge := random_supportedKernelProjectionEdge_trace_le s.kind Ω hfinite hpos hd hτ ε r a ha hr
    ht htT hp m n hmm hmn hsm (fun U => s.right.symbol_supported ε r hs.2 U)
    (mul_nonneg hb s.left.bound.coe_nonneg) s.right.bound.coe_nonneg hCm
    (s.right.commutatorBound ε T).coe_nonneg hnm (fun U => (hn U).1)
    (fun U => (hmcomm U).1) (fun U => (hn U).2.1)
    (fun U => (hmcomm U).2) (fun U => (hn U).2.2)
  change (∀ U, IsTraceClass (Z U)) ∧ Integrable (fun U => operatorTrace (Z U)) _ ∧ _ at hedge
  have hE (U : OrthogonalFrame d) : IsTraceClass (E U) :=
    s.angularOperator_isTraceClass Ω hfinite hs hτ ε r a U
  have hpair := random_hilbertSchmidt_pairing_rate (frameAverage d) E R (fun _ => 1) (fun _ => 1)
    (s.angularOperator_weaklyMeasurable Ω v hτ ε r a) hmR
    (WeaklyMeasurableOperators.const 1) (WeaklyMeasurableOperators.const 1)
    (s.angularSquareConstant_nonneg ε L T) (sq_nonneg (4 * C)) hB
    (by exact_mod_cast (by omega : 0 < d)) zero_le_one zero_le_one
    (s.angularOperator_mean_square Ω hfinite hpos hd ε r a ha hr hs ht htT hp hτ)
    (probability_hilbertSchmidtSq_le_of_norm (frameAverage d) R hR h4C hB hnR)
    (by intro U; exact ContinuousLinearMap.norm_id_le) (by intro U; exact ContinuousLinearMap.norm_id_le)
  simp only [mul_one, one_mul, Real.sqrt_sq h4C] at hpair
  have hc (U : OrthogonalFrame d) : IsTraceClass (E U * (P * M U)) := (hE U).comp_right _
  have hcollapsed (U : OrthogonalFrame d) : operatorTrace (E U * (P * M U)) = operatorTrace (Z U) := by
    have h := operatorTrace_cyclic ((hE U).comp_right P) (M U)
    simp only [← ContinuousLinearMap.mul_def] at h
    calc
      _ = operatorTrace (M U * (E U * P)) := by simpa only [mul_assoc] using h.symm
      _ = _ := by
        congr 1
        simp only [Z, E, FrameCompactEdge.angularOperator, m, n, boundedSymbolMul_operator, ← mul_assoc]
        rfl
  have he (U : OrthogonalFrame d) : operatorTrace (E U * Y U) =
      operatorTrace (Z U) + operatorTrace (E U * R U) := by
    have hsplit : E U * Y U = E U * (P * M U) + E U * R U := by dsimp only [R]; rw [mul_sub]; abel
    have hER : IsTraceClass (E U * R U) := (hE U).comp_right (R U)
    rw [hsplit, operatorTrace_add (hc U) hER, hcollapsed]
  have hi := (hedge.2.1.add hpair.2.1).congr (Filter.Eventually.of_forall fun U => (he U).symm)
  refine ⟨fun U => (hE U).comp_right (Y U), hi, ?_⟩
  have h := integral_mono hi.norm (hedge.2.1.norm.add hpair.2.1.norm)
    (fun U => by rw [he]; exact norm_add_le _ _)
  simp only [Pi.add_apply] at h
  rw [integral_add hedge.2.1.norm hpair.2.1.norm] at h
  exact h.trans ((add_le_add hedge.2.2 hpair.2.2).trans_eq (by
    dsimp only [b, C, Cm, B, us, frameCompactEdgeProjectionConstant]; ring))

end HighDimensionalNeumannPolya
