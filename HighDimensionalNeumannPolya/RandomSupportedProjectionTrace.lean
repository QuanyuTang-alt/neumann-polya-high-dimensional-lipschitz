module

public import HighDimensionalNeumannPolya.FrameCompactRadialWeights

/-!
Two-projection angular traces with frame-dependent endpoint multipliers.
Both endpoints and the angular insertion use the same frame. Genuine
trace symmetrization and random Hilbert--Schmidt pairing retain the
source's B / sqrt(d) bound without an independence assumption.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem random_supportedProjectionEdge_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    (m n : OrthogonalFrame d → BoundedSymbol (Point d))
    (hmm : WeaklyMeasurableOperators (fun U => (m U).operator volume))
    (hmn : WeaklyMeasurableOperators (fun U => (n U).operator volume))
    (hsm : ∀ U ξ, shellX d t ξ < 0 → (m U).symbol ξ = 0)
    (hsn : ∀ U ξ, shellX d t ξ < 0 → (n U).symbol ξ = 0)
    {b c Cm Cn : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hCm : 0 ≤ Cm) (hCn : 0 ≤ Cn)
    (hnm : ∀ U, ‖(m U).operator volume‖ ≤ b)
    (hnn : ∀ U, ‖(n U).operator volume‖ ≤ c)
    (hcm : ∀ U, IsHilbertSchmidt (positionCommutator Ω (m U)))
    (hcn : ∀ U, IsHilbertSchmidt (positionCommutator Ω (n U)))
    (hncm : ∀ U, hilbertSchmidtNorm (positionCommutator Ω (m U)) ≤
      Cm * Real.sqrt (relativeHeatMass Ω hfinite))
    (hncn : ∀ U, hilbertSchmidtNorm (positionCommutator Ω (n U)) ≤
      Cn * Real.sqrt (relativeHeatMass Ω hfinite)) :
    let Z := fun U : OrthogonalFrame d => (m U).operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω) *
        (n U).operator volume * positionProjection Ω
    (∀ U, IsTraceClass (Z U)) ∧
      Integrable (fun U => operatorTrace (Z U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (Z U)‖ ∂frameAverage d) ≤
        (b * Cn + c * Cm) * Real.sqrt (angularEdgeHeatConstant ε 0 L 1 1 T 1) *
          relativeHeatMass Ω hfinite / (2 * Real.sqrt d) := by
  let P := positionProjection Ω
  let F := closedShellSymbol (d := d) t
  let E := fun U : OrthogonalFrame d => F.operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) P * F.operator volume
  let V := fun U : OrthogonalFrame d =>
    (n U).operator volume * P * (m U).operator volume -
      (m U).operator volume * P * (n U).operator volume
  let Z := fun U : OrthogonalFrame d => (m U).operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) P * (n U).operator volume * P
  let B := relativeHeatMass Ω hfinite
  let C := b * Cn + c * Cm
  have hB : 0 ≤ B := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hb hCn) (mul_nonneg hc hCm)
  have hMP (U : OrthogonalFrame d) : IsHilbertSchmidt ((m U).operator volume * P) :=
    positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite (m U)
      (shellSupportedSymbol_norm_sq_integrable t (m U) (hsm U))
  have hNP (U : OrthogonalFrame d) : IsHilbertSchmidt ((n U).operator volume * P) :=
    positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite (n U)
      (shellSupportedSymbol_norm_sq_integrable t (n U) (hsn U))
  have hZ (U : OrthogonalFrame d) : IsTraceClass (Z U) := by
    simpa only [Z, multiplierCommutator, ← ContinuousLinearMap.mul_def] using
      (projectionEdge_trace_antisymmetric P ((frameAngularSymbol ε r a U).operator volume)
        ((m U).operator volume) ((n U).operator volume)
        (boundedSymbol_operator_mul_comm volume _ _)
        (boundedSymbol_operator_mul_comm volume _ _) (hMP U) (hNP U)).1
  have hV (U : OrthogonalFrame d) : IsHilbertSchmidt (V U) ∧
      hilbertSchmidtNorm (V U) ≤ C * Real.sqrt B := by
    have h := projection_displacement_path_hilbertSchmidt P
      ((m U).operator volume) ((n U).operator volume)
      (boundedSymbol_operator_mul_comm volume _ _) (hcm U) (hcn U)
    refine ⟨h.1, h.2.trans ?_⟩
    exact (add_le_add
      (mul_le_mul (hnm U) (hncn U) (hilbertSchmidtNorm_nonneg _) hb)
      (mul_le_mul (hnn U) (hncm U) (hilbertSchmidtNorm_nonneg _) hc)).trans_eq (by
        dsimp only [C]; ring)
  have hmV : WeaklyMeasurableOperators V :=
    ((hmn.mul (WeaklyMeasurableOperators.const P)).mul hmm).sub
      ((hmm.mul (WeaklyMeasurableOperators.const P)).mul hmn)
  have hmE : WeaklyMeasurableOperators E :=
    ((WeaklyMeasurableOperators.const (F.operator volume)).mul
      (weaklyMeasurable_angularCommutator ε r a P)).mul
        (WeaklyMeasurableOperators.const (F.operator volume))
  have hVsq := probability_hilbertSchmidtSq_le_of_norm (frameAverage d) V
    (fun U => (hV U).1) hC hB (fun U => (hV U).2)
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hF : ∀ ξ, frozenXSymbol 0 ((d : ℝ) / 2) t ξ < 0 → F.symbol ξ = 0 := by
    intro ξ hξ
    apply closedShellSymbol_zero
    simpa only [frozenXSymbol_zero_eq_shellX] using hξ
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  have hEsq : (∫⁻ U, hilbertSchmidtSq (E U) ∂frameAverage d) ≤
      ENNReal.ofReal (angularEdgeHeatConstant ε 0 L 1 1 T 1 * B / d) := by
    have h := averaged_position_angular_edge_heat_le Ω hfinite hpos hd ε 0 r a ha hr
      ht htT hp' F F hF hF e he
    simp only [← ContinuousLinearMap.mul_def, ← mul_assoc] at h
    exact h.trans_eq (by
      congr 1
      unfold angularEdgeHeatConstant
      dsimp only [F, closedShellSymbol, B]
      simp only [NNReal.coe_one]
      ring)
  have hpair := random_hilbertSchmidt_pairing_rate (frameAverage d) E V
    (fun _ => 1) (fun _ => 1) hmE hmV
    (WeaklyMeasurableOperators.const 1) (WeaklyMeasurableOperators.const 1)
    (angularEdgeHeatConstant_nonneg ε 0 L 1 1 T 1) (sq_nonneg C) hB
    (by exact_mod_cast (by omega : 0 < d)) zero_le_one zero_le_one hEsq hVsq
    (by intro U; exact ContinuousLinearMap.norm_id_le)
    (by intro U; exact ContinuousLinearMap.norm_id_le)
  simp only [mul_one, one_mul, Real.sqrt_sq hC] at hpair
  have hEU : ∀ᵐ U ∂frameAverage d, IsHilbertSchmidt (E U) :=
    ae_lt_top hmE.hilbertSchmidtSq (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEsq)
  have heq : ∀ᵐ U ∂frameAverage d, operatorTrace (E U * V U) = 2 * operatorTrace (Z U) := by
    filter_upwards [hEU] with U hU
    have hFm := closedShellSymbol_mul_supported t (m U) (hsm U)
    have hFn := closedShellSymbol_mul_supported t (n U) (hsn U)
    have hmF : (m U).operator volume * F.operator volume = (m U).operator volume := by
      rw [boundedSymbol_operator_mul_comm, hFm]
    have hnF : (n U).operator volume * F.operator volume = (n U).operator volume := by
      rw [boundedSymbol_operator_mul_comm, hFn]
    simpa only [E, V, Z, multiplierCommutator, ← ContinuousLinearMap.mul_def] using
      (supportedProjectionEdge_trace_symmetrized P
        ((frameAngularSymbol ε r a U).operator volume) (F.operator volume)
        ((m U).operator volume) ((n U).operator volume)
        (boundedSymbol_operator_mul_comm volume _ _)
        (boundedSymbol_operator_mul_comm volume _ _) hmF hFn hnF hFm (hMP U) (hNP U) hU).2
  have hi : Integrable (fun U => operatorTrace (Z U)) (frameAverage d) := by
    apply (hpair.2.1.const_mul ((2 : ℂ)⁻¹)).congr
    filter_upwards [heq] with U hU
    rw [hU]
    simp only [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  have hin : (∫ U, ‖operatorTrace (E U * V U)‖ ∂frameAverage d) =
      2 * ∫ U, ‖operatorTrace (Z U)‖ ∂frameAverage d := by
    calc
      _ = ∫ U, 2 * ‖operatorTrace (Z U)‖ ∂frameAverage d := by
        apply integral_congr_ae
        filter_upwards [heq] with U hU
        rw [hU, norm_mul]
        norm_num only [Complex.norm_ofNat]
      _ = _ := integral_const_mul _ _
  refine ⟨hZ, hi, ?_⟩
  rw [hin] at hpair
  have h := hpair.2.2
  change (∫ U, ‖operatorTrace (Z U)‖ ∂frameAverage d) ≤ _
  dsimp only [C, B] at h
  calc
    _ = (2 * ∫ U, ‖operatorTrace (Z U)‖ ∂frameAverage d) / 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)
    _ = _ := by ring

end HighDimensionalNeumannPolya
