module

public import HighDimensionalNeumannPolya.FrameCompactProjectionWords
public import HighDimensionalNeumannPolya.RandomSupportedKernelProjectionTrace

/-!
The pure-projection complementary path may contain arbitrarily many
smooth angular factors. Collapse its actual operator, pair the error
in the same random frame, and symmetrize the surviving two-kernel trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def frameCompactAngularProjectionConstant (kind : RadialKernelKind) (ε L : ℝ≥0) (T : ℝ)
    (us : List SmoothAngularRadialWeight) (z w : CompactRadialProfile) : ℝ :=
  (frameCompactProductBudget us * z.bound * (w.commutatorBound T : ℝ) +
    (w.bound : ℝ) * (frameCompactProductBudget us * (z.commutatorBound T : ℝ) +
      (z.bound : ℝ) * frameCompactCommutatorBudget ε T us)) *
        Real.sqrt (angularEdgeHeatConstant ε 0 L 1 1 T kind.angularOrder) / 2 +
    4 * frameCompactCommutatorBudget ε T us *
      Real.sqrt (angularEdgeHeatConstant ε 0 L z.bound w.bound T kind.angularOrder)

variable {d : ℕ}

set_option maxHeartbeats 800000 in
theorem frameCompactAngular_projectionWord_trace_le (kind : RadialKernelKind)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (us : List SmoothAngularRadialWeight) (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hs : ∀ u ∈ us, v + u.radial.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    let Y := fun U : OrthogonalFrame d => projectionWord (positionProjection Ω)
      (frameCompactLetters ε r v T us U)
    let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (kind.operator Ω τ hτ) *
        (w.symbol v).operator volume
    (∀ U, IsTraceClass (E U * Y U)) ∧
      Integrable (fun U => operatorTrace (E U * Y U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (E U * Y U)‖ ∂frameAverage d) ≤
        frameCompactAngularProjectionConstant kind ε L T us z w *
          relativeHeatMass Ω hfinite / Real.sqrt d := by
  let P := positionProjection Ω
  let Y := fun U : OrthogonalFrame d => projectionWord P (frameCompactLetters ε r v T us U)
  let M := fun U : OrthogonalFrame d => (frameCompactFreeSymbol ε r v us U).operator volume
  let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) (kind.operator Ω τ hτ) *
      (w.symbol v).operator volume
  let R := fun U : OrthogonalFrame d => Y U - P * M U
  let m := fun U : OrthogonalFrame d =>
    boundedSymbolMul (frameCompactFreeSymbol ε r v us U) (z.symbol v)
  let n := fun _ : OrthogonalFrame d => w.symbol (d := d) v
  let Z := fun U : OrthogonalFrame d => (m U).operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) (kind.operator Ω τ hτ) *
      (n U).operator volume * P
  let B := relativeHeatMass Ω hfinite
  let b := frameCompactProductBudget us
  let C := frameCompactCommutatorBudget ε T us
  let Cm := b * (z.commutatorBound T : ℝ) + (z.bound : ℝ) * C
  have hB : 0 ≤ B := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hb : 0 ≤ b := frameCompactProductBudget_nonneg us
  have hC : 0 ≤ C := frameCompactCommutatorBudget_nonneg ε T us
  have h4C : 0 ≤ 4 * C := mul_nonneg (by norm_num) hC
  have hCm : 0 ≤ Cm := add_nonneg (mul_nonneg hb (z.commutatorBound T).coe_nonneg)
    (mul_nonneg z.bound.coe_nonneg hC)
  have hred (U : OrthogonalFrame d) :=
    frameCompactProjectionWord_reduction Ω hfinite hpos hd ε r hr ht htT hp us hs U
  have hzc := z.letter_controlled Ω hfinite hpos hd hz ht htT hp
  have hwc := w.letter_controlled Ω hfinite hpos hd hw ht htT hp
  have hnM (U : OrthogonalFrame d) : ‖M U‖ ≤ b := (hred U).1
  have hMcomm (U : OrthogonalFrame d) : IsHilbertSchmidt (M U * P - P * M U) :=
    (hred U).2.1
  have hnMcomm (U : OrthogonalFrame d) :
      hilbertSchmidtNorm (M U * P - P * M U) ≤ C * Real.sqrt B := (hred U).2.2.1
  have hR (U : OrthogonalFrame d) : IsHilbertSchmidt (R U) := (hred U).2.2.2.2.1
  have hnR (U : OrthogonalFrame d) : hilbertSchmidtNorm (R U) ≤ 4 * C * Real.sqrt B :=
    (le_add_of_nonneg_left (hilbertSchmidtNorm_nonneg _)).trans (hred U).2.2.2.2.2
  have hmR : WeaklyMeasurableOperators R :=
    (weaklyMeasurable_frameCompactProjectionWord Ω ε r v T us).sub
      ((WeaklyMeasurableOperators.const P).mul
        (weaklyMeasurable_frameCompactFreeSymbol ε r v us))
  have hmm : WeaklyMeasurableOperators (fun U => (m U).operator volume) := by
    simp only [m, boundedSymbolMul_operator]
    exact (weaklyMeasurable_frameCompactFreeSymbol ε r v us).mul
      (WeaklyMeasurableOperators.const _)
  have hmn : WeaklyMeasurableOperators (fun U => (n U).operator volume) :=
    WeaklyMeasurableOperators.const ((w.symbol v).operator volume)
  have hsm : ∀ U ξ, shellX d t ξ < 0 → (m U).symbol ξ = 0 := by
    intro U ξ hξ
    change _ * (z.symbol v).symbol ξ = 0
    rw [z.symbol_supported hz ξ hξ, mul_zero]
  have hnm (U : OrthogonalFrame d) : ‖(m U).operator volume‖ ≤ b * z.bound := by
    simp only [m, boundedSymbolMul_operator]
    exact (norm_mul_le _ _).trans (mul_le_mul (hnM U) ((z.symbol v).norm_operator_le volume)
      (norm_nonneg _) hb)
  have hmcomm (U : OrthogonalFrame d) : IsHilbertSchmidt (positionCommutator Ω (m U)) ∧
      hilbertSchmidtNorm (positionCommutator Ω (m U)) ≤ Cm * Real.sqrt B := by
    have he : positionCommutator Ω (m U) =
        M U * ((z.symbol v).operator volume * P - P * (z.symbol v).operator volume) +
          (M U * P - P * M U) * (z.symbol v).operator volume := by
      simp only [positionCommutator, m, boundedSymbolMul_operator]
      exact projection_product_commutator P (M U) ((z.symbol v).operator volume)
    rw [he]
    have h₁ := hzc.2.1.comp_left (M U)
    have h₂ := (hMcomm U).comp_right ((z.symbol v).operator volume)
    refine ⟨h₁.add h₂, (hilbertSchmidtNorm_add_le h₁ h₂).trans ?_⟩
    have hn₁ := (hilbertSchmidtNorm_comp_left_le hzc.2.1 (M U)).trans
      (mul_le_mul (hnM U) hzc.2.2 (hilbertSchmidtNorm_nonneg _) hb)
    have hn₂ := (hilbertSchmidtNorm_comp_right_le (hMcomm U) ((z.symbol v).operator volume)).trans
      (mul_le_mul ((z.symbol v).norm_operator_le volume) (hnMcomm U)
        (hilbertSchmidtNorm_nonneg _) z.bound.coe_nonneg)
    exact (add_le_add hn₁ hn₂).trans_eq (by
      change b * ((z.commutatorBound T : ℝ) * Real.sqrt B) +
        (z.bound : ℝ) * (C * Real.sqrt B) = Cm * Real.sqrt B
      dsimp only [Cm]
      ring)
  have hedge := random_supportedKernelProjectionEdge_trace_le kind Ω hfinite hpos hd hτ ε r a ha hr
    ht htT hp m n hmm hmn hsm (fun _ => w.symbol_supported hw)
    (mul_nonneg hb z.bound.coe_nonneg) w.bound.coe_nonneg hCm (w.commutatorBound T).coe_nonneg
    hnm (fun _ => (w.symbol v).norm_operator_le volume)
    (fun U => (hmcomm U).1) (fun _ => hwc.2.1)
    (fun U => (hmcomm U).2) (fun _ => hwc.2.2)
  change (∀ U, IsTraceClass (Z U)) ∧ Integrable (fun U => operatorTrace (Z U)) _ ∧ _ at hedge
  let s : SupportedRadialEdge := ⟨kind, z, w⟩
  have hE (U : OrthogonalFrame d) : IsTraceClass (E U) :=
    s.angularOperator_isTraceClass Ω hfinite ⟨hz, hw⟩ hτ ε r a U
  have hmE : WeaklyMeasurableOperators E :=
    s.angularOperator_weaklyMeasurable Ω v hτ ε r a
  have hEsq : (∫⁻ U, hilbertSchmidtSq (E U) ∂frameAverage d) ≤
      ENNReal.ofReal (angularEdgeHeatConstant ε 0 L z.bound w.bound T kind.angularOrder * B / d) :=
    s.angularOperator_mean_square Ω hfinite hpos hd ε r a ha hr ⟨hz, hw⟩ ht htT hp
      hτ
  have hRsq := probability_hilbertSchmidtSq_le_of_norm (frameAverage d) R hR
    h4C hB hnR
  have hpair := random_hilbertSchmidt_pairing_rate (frameAverage d) E R
    (fun _ => 1) (fun _ => 1) hmE hmR
    (WeaklyMeasurableOperators.const 1) (WeaklyMeasurableOperators.const 1)
    (angularEdgeHeatConstant_nonneg ε 0 L z.bound w.bound T kind.angularOrder)
    (sq_nonneg (4 * C)) hB
    (by exact_mod_cast (by omega : 0 < d)) zero_le_one zero_le_one hEsq hRsq
    (by intro U; exact ContinuousLinearMap.norm_id_le)
    (by intro U; exact ContinuousLinearMap.norm_id_le)
  simp only [mul_one, one_mul, Real.sqrt_sq h4C] at hpair
  have hcollapsedClass (U : OrthogonalFrame d) : IsTraceClass (E U * (P * M U)) := by
    exact (hE U).comp_right _
  have hcollapsed (U : OrthogonalFrame d) :
      operatorTrace (E U * (P * M U)) = operatorTrace (Z U) := by
    have h := operatorTrace_cyclic ((hE U).comp_right P) (M U)
    simp only [← ContinuousLinearMap.mul_def] at h
    calc
      _ = operatorTrace (M U * (E U * P)) := by simpa only [mul_assoc] using h.symm
      _ = _ := by
        congr 1
        simp only [Z, E, m, n, boundedSymbolMul_operator, ← mul_assoc]
        rfl
  have hsplit (U : OrthogonalFrame d) : E U * Y U = E U * (P * M U) + E U * R U := by
    dsimp only [R]
    rw [mul_sub]
    abel
  have htraceSplit (U : OrthogonalFrame d) :
      operatorTrace (E U * Y U) = operatorTrace (Z U) + operatorTrace (E U * R U) := by
    have hER : IsTraceClass (E U * R U) := (hE U).comp_right (R U)
    rw [hsplit, operatorTrace_add (hcollapsedClass U) hER, hcollapsed]
  have hi : Integrable (fun U => operatorTrace (E U * Y U)) (frameAverage d) :=
    (hedge.2.1.add hpair.2.1).congr
      (Filter.Eventually.of_forall fun U => (htraceSplit U).symm)
  refine ⟨fun U => (hE U).comp_right (Y U), hi, ?_⟩
  have hpoint : ∀ᵐ U ∂frameAverage d, ‖operatorTrace (E U * Y U)‖ ≤
      ‖operatorTrace (Z U)‖ + ‖operatorTrace (E U * R U)‖ :=
    Filter.Eventually.of_forall fun U => by rw [htraceSplit]; exact norm_add_le _ _
  have h := integral_mono_ae hi.norm (hedge.2.1.norm.add hpair.2.1.norm) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add hedge.2.1.norm hpair.2.1.norm] at h
  exact h.trans ((add_le_add hedge.2.2 hpair.2.2).trans_eq (by
    dsimp only [b, C, Cm, B, frameCompactAngularProjectionConstant]; ring))

theorem uniform_frameCompactAngular_projectionWords {T : ℝ} :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ,
          ∀ us : List SmoothAngularRadialWeight, ∀ z w : CompactRadialProfile,
            v + z.radius ≤ t → v + w.radius ≤ t →
              (∀ u ∈ us, v + u.radial.radius ≤ t) → ∀ ε : ℝ≥0, ∀ r : Point d,
                ∀ a : BoundedContinuousFunction (ℝ × ℝ) ℝ, ∀ L : ℝ≥0,
                  LipschitzWith L a → (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
                    ∀ kind : RadialKernelKind, ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                    let Y := fun U : OrthogonalFrame d => projectionWord (positionProjection Ω)
                      (frameCompactLetters ε r v T us U)
                    let E := fun U : OrthogonalFrame d => (z.symbol v).operator volume *
                      multiplierCommutator (frameAngularSymbol ε r a U) (kind.operator Ω τ hτ) *
                        (w.symbol v).operator volume
                    (∀ U, IsTraceClass (E U * Y U)) ∧
                      Integrable (fun U => operatorTrace (E U * Y U)) (frameAverage d) ∧
                      (∫ U, ‖operatorTrace (E U * Y U)‖ ∂frameAverage d) ≤
                        frameCompactAngularProjectionConstant kind ε L T us z w *
                          relativeHeatMass Ω hfinite / Real.sqrt d := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v us z w hz hw hs ε r a L ha hr kind τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  exact frameCompactAngular_projectionWord_trace_le kind Ω hfinite hpos hd4 hτ ε r a ha hr
    us z w hz hw hs ht htT hp

end HighDimensionalNeumannPolya
