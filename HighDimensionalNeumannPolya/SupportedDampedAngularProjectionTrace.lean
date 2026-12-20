module

public import HighDimensionalNeumannPolya.MixedAngularSymmetrization

/-!
The mixed two-kernel angular edge has averaged absolute trace O(B/sqrt d).
The angular difference is in q_tau P; the other edge is P. The kernel
swap proves the cancellation, and the radial commutators supply the
second Hilbert--Schmidt factor.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem shellSupported_dampedSandwich_trace_zero
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) (t : ℝ) (m n : BoundedSymbol (Point d))
    (hm : ∀ ξ, shellX d t ξ < 0 → m.symbol ξ = 0)
    (hn : ∀ ξ, shellX d t ξ < 0 → n.symbol ξ = 0) :
    IsTraceClass (m.operator volume * dampedPositionOperator Ω τ hτ * n.operator volume) ∧
      operatorTrace (m.operator volume * dampedPositionOperator Ω τ hτ * n.operator volume) = 0 := by
  have hmem (u : BoundedSymbol (Point d))
      (hu : ∀ ξ, shellX d t ξ < 0 → u.symbol ξ = 0) : MemLp u.symbol 2 volume := by
    apply frozenSupported_memLp 0 t u
    intro ξ hξ
    exact hu ξ (by simpa only [frozenXSymbol_zero_eq_shellX] using hξ)
  have hmconj : ∀ ξ, shellX d t ξ < 0 → m.conjugate.symbol ξ = 0 := by
    intro ξ hξ
    change (starRingEnd ℂ) (m.symbol ξ) = 0
    rw [hm ξ hξ, map_zero]
  have he : m.conjugate.conjugate.operator volume = m.operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    exact starRingEnd_self_apply _
  have h := dampedPositionSandwich_trace_zero Ω hfinite hτ m.conjugate n
    (hmem m.conjugate hmconj) (hmem n hn)
  rw [he] at h
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using h

theorem shellSupported_dampedAngular_trace_zero
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) (t : ℝ) (a m n : BoundedSymbol (Point d))
    (hm : ∀ ξ, shellX d t ξ < 0 → m.symbol ξ = 0)
    (hn : ∀ ξ, shellX d t ξ < 0 → n.symbol ξ = 0) :
    IsTraceClass (m.operator volume * multiplierCommutator a (dampedPositionOperator Ω τ hτ) *
      n.operator volume) ∧
      operatorTrace (m.operator volume * multiplierCommutator a (dampedPositionOperator Ω τ hτ) *
        n.operator volume) = 0 := by
  rw [multiplierCommutator_sandwich]
  exact multiplierCommutator_trace_zero a
    (shellSupported_dampedSandwich_trace_zero Ω hfinite hτ t m n hm hn).1

theorem supportedDampedProjectionEdge_average_trace_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (ε : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) (m n : BoundedSymbol (Point d))
    (hsm : ∀ ξ, shellX d t ξ < 0 → m.symbol ξ = 0)
    (hsn : ∀ ξ, shellX d t ξ < 0 → n.symbol ξ = 0)
    {Cm Cn : ℝ≥0}
    (hcm : hilbertSchmidtSq (positionCommutator Ω m) ≤
      ENNReal.ofReal ((Cm : ℝ) ^ 2 * relativeHeatMass Ω hfinite))
    (hcn : hilbertSchmidtSq (positionCommutator Ω n) ≤
      ENNReal.ofReal ((Cn : ℝ) ^ 2 * relativeHeatMass Ω hfinite)) :
    let Z := fun U : OrthogonalFrame d => m.operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (dampedPositionOperator Ω τ hτ) *
        n.operator volume * positionProjection Ω
    (∀ U, IsTraceClass (Z U)) ∧
      Integrable (fun U => operatorTrace (Z U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (Z U)‖ ∂frameAverage d) ≤
        ((m.bound : ℝ) * Cn + (n.bound : ℝ) * Cm) *
          Real.sqrt (angularEdgeHeatConstant ε 0 L 1 1 T 3) *
            relativeHeatMass Ω hfinite / (2 * Real.sqrt d) := by
  let B := relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := relativeHeatMass_nonneg Ω hfinite hpos hd
  let P := positionProjection Ω
  let S := dampedPositionOperator Ω τ hτ
  let F := closedShellSymbol (d := d) t
  let E := fun U : OrthogonalFrame d => F.operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) S * F.operator volume
  let Z := fun U : OrthogonalFrame d => m.operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) S * n.operator volume * P
  change (∀ U, IsTraceClass (Z U)) ∧ Integrable (fun U => operatorTrace (Z U)) _ ∧ _
  have hCm : IsHilbertSchmidt (positionCommutator Ω m) := hcm.trans_lt ENNReal.ofReal_lt_top
  have hCn : IsHilbertSchmidt (positionCommutator Ω n) := hcn.trans_lt ENNReal.ofReal_lt_top
  have hnCm : hilbertSchmidtNorm (positionCommutator Ω m) ≤ (Cm : ℝ) * Real.sqrt B :=
    hilbertSchmidtNorm_le_scale_sqrt Cm.coe_nonneg
      (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (sq_nonneg _) hB) hcm)
  have hnCn : hilbertSchmidtNorm (positionCommutator Ω n) ≤ (Cn : ℝ) * Real.sqrt B :=
    hilbertSchmidtNorm_le_scale_sqrt Cn.coe_nonneg
      (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (sq_nonneg _) hB) hcn)
  have hFm : F.operator volume * m.operator volume = m.operator volume :=
    closedShellSymbol_mul_supported t m hsm
  have hFn : F.operator volume * n.operator volume = n.operator volume :=
    closedShellSymbol_mul_supported t n hsn
  have hmF : m.operator volume * F.operator volume = m.operator volume := by
    rw [boundedSymbol_operator_mul_comm, hFm]
  have hnF : n.operator volume * F.operator volume = n.operator volume := by
    rw [boundedSymbol_operator_mul_comm, hFn]
  have hAP := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m
    (shellSupportedSymbol_norm_sq_integrable t m hsm)
  have hBP := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite n
    (shellSupportedSymbol_norm_sq_integrable t n hsn)
  have hclass (U : OrthogonalFrame d) : IsTraceClass
      (m.operator volume * multiplierCommutator (frameAngularSymbol ε r a U) S * n.operator volume) :=
    (shellSupported_dampedAngular_trace_zero Ω hfinite hτ t _ m n hsm hsn).1
  have hclass' (U : OrthogonalFrame d) : IsTraceClass
      (n.operator volume * multiplierCommutator (frameAngularSymbol ε r a U) S * m.operator volume) :=
    (shellSupported_dampedAngular_trace_zero Ω hfinite hτ t _ n m hsn hsm).1
  have hZ (U : OrthogonalFrame d) : IsTraceClass (Z U) := (hclass U).comp_right P
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hsupport : ∀ ξ, frozenXSymbol 0 ((d : ℝ) / 2) t ξ < 0 → F.symbol ξ = 0 := by
    intro ξ hξ
    apply closedShellSymbol_zero
    simpa only [frozenXSymbol_zero_eq_shellX] using hξ
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  obtain ⟨hE, hiE, hnE⟩ := averaged_damped_position_angular_edge_norm_rate Ω hfinite hpos hd
    ε 0 r a ha hr ht htT hp' hτ F F hsupport hsupport e he
  change (∀ᵐ U ∂frameAverage d, IsHilbertSchmidt (E U)) at hE
  change Integrable (fun U => hilbertSchmidtNorm (E U)) (frameAverage d) at hiE
  change (∫ U, hilbertSchmidtNorm (E U) ∂frameAverage d) ≤
    Real.sqrt (angularEdgeHeatConstant ε 0 L 1 1 T 3) * Real.sqrt B / Real.sqrt d at hnE
  have hmtrace : AEStronglyMeasurable (fun U => operatorTrace (Z U)) (frameAverage d) := by
    apply aestronglyMeasurable_operatorTrace_of_weak _ _ _ (Filter.Eventually.of_forall hZ)
    intro f g
    simpa only [Z, mul_assoc] using
      measurable_angularSandwich_inner ε r a (m.operator volume) S (n.operator volume * P) f g
  let C := (m.bound : ℝ) * Cn + (n.bound : ℝ) * Cm
  have hpoint : ∀ᵐ U ∂frameAverage d,
      ‖operatorTrace (Z U)‖ ≤ (C * Real.sqrt B / 2) * hilbertSchmidtNorm (E U) := by
    filter_upwards [hE] with U hU
    have hem : m.operator volume * E U * n.operator volume =
        m.operator volume * multiplierCommutator (frameAngularSymbol ε r a U) S *
          n.operator volume := by
      dsimp only [E]
      simp only [← mul_assoc, hmF]
      simp only [mul_assoc, hFn]
    have hen : n.operator volume * E U * m.operator volume =
        n.operator volume * multiplierCommutator (frameAngularSymbol ε r a U) S *
          m.operator volume := by
      dsimp only [E]
      simp only [← mul_assoc, hnF]
      simp only [mul_assoc, hFm]
    have hEm : IsHilbertSchmidt (m.operator volume *
        multiplierCommutator (frameAngularSymbol ε r a U) S * n.operator volume) :=
      hem ▸ (hU.comp_left _).comp_right _
    have hEn : IsHilbertSchmidt (n.operator volume *
        multiplierCommutator (frameAngularSymbol ε r a U) S * m.operator volume) :=
      hen ▸ (hU.comp_left _).comp_right _
    have hswap := dampedAngular_projection_trace_antisymmetric Ω hfinite hτ t
      (frameAngularSymbol ε r a U) m n hsm hsn hEm hEn
    have hmcyc := operatorTrace_cyclic (hclass U) P
    have hncyc := operatorTrace_cyclic (hclass' U) P
    simp only [← ContinuousLinearMap.mul_def] at hmcyc hncyc
    rw [hmcyc, hncyc] at hswap
    have h := supportedMixedEdge_trace_norm_le P S
      ((frameAngularSymbol ε r a U).operator volume) (F.operator volume)
      (m.operator volume) (n.operator volume) hmF hFn hnF hFm
      (boundedSymbol_operator_mul_comm volume m n) hAP hBP hCm hCn hU hswap
    have hn : ‖m.operator volume‖ * hilbertSchmidtNorm (positionCommutator Ω n) +
        ‖n.operator volume‖ * hilbertSchmidtNorm (positionCommutator Ω m) ≤ C * Real.sqrt B :=
      (add_le_add
        (mul_le_mul (m.norm_operator_le volume) hnCn (hilbertSchmidtNorm_nonneg _) m.bound.coe_nonneg)
        (mul_le_mul (n.norm_operator_le volume) hnCm (hilbertSchmidtNorm_nonneg _) n.bound.coe_nonneg)
        ).trans_eq (by dsimp only [C]; ring)
    have hbound := h.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (hilbertSchmidtNorm_nonneg _)) (by norm_num))
    change ‖operatorTrace (Z U)‖ ≤ hilbertSchmidtNorm (E U) * (C * Real.sqrt B) / 2 at hbound
    exact hbound.trans_eq (by ring)
  have hi : Integrable (fun U => operatorTrace (Z U)) (frameAverage d) :=
    (hiE.const_mul (C * Real.sqrt B / 2)).mono' hmtrace hpoint
  refine ⟨hZ, hi, ?_⟩
  have h := integral_mono_ae hi.norm (hiE.const_mul (C * Real.sqrt B / 2)) hpoint
  rw [integral_const_mul] at h
  apply h.trans ((mul_le_mul_of_nonneg_left hnE (by
    dsimp only [C]
    positivity : 0 ≤ C * Real.sqrt B / 2)).trans_eq ?_)
  calc
    _ = C * Real.sqrt (angularEdgeHeatConstant ε 0 L 1 1 T 3) * Real.sqrt B ^ 2 /
        (2 * Real.sqrt d) := by ring
    _ = _ := by rw [Real.sq_sqrt hB]

end HighDimensionalNeumannPolya
