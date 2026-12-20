module

public import HighDimensionalNeumannPolya.SymmetricProjectionEdge
public import HighDimensionalNeumannPolya.AngularKernelTrace
public import HighDimensionalNeumannPolya.AngularEdgeRates
public import HighDimensionalNeumannPolya.BoundedSymbolProducts
public import HighDimensionalNeumannPolya.SupportedFixedProducts

/-!
Actual angular traces against a two-projection radial path.
Compact shell envelopes preserve both endpoints, the trace is measurable
and integrable, and symmetrization gives the relative sqrt(d) rate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def closedShellSymbol (t : ℝ) : BoundedSymbol (Point d) where
  symbol := {ξ | 0 ≤ shellX d t ξ}.indicator (fun _ => 1)
  measurable := measurable_const.indicator
    (measurableSet_le measurable_const (continuous_shellX d t).measurable)
  bound := 1
  norm_le ξ := by
    by_cases hξ : ξ ∈ {ξ : Point d | 0 ≤ shellX d t ξ}
    · simp only [indicator_of_mem hξ, norm_one, NNReal.coe_one]
      exact le_rfl
    · simp only [indicator_of_notMem hξ, norm_zero, NNReal.coe_one, zero_le_one]

theorem closedShellSymbol_zero (t : ℝ) (ξ : Point d) (hξ : shellX d t ξ < 0) :
    (closedShellSymbol t).symbol ξ = 0 := by
  change {ξ : Point d | 0 ≤ shellX d t ξ}.indicator (fun _ => (1 : ℂ)) ξ = 0
  exact indicator_of_notMem (show ξ ∉ {ξ : Point d | 0 ≤ shellX d t ξ} from not_le.mpr hξ) _

theorem closedShellSymbol_mul_supported (t : ℝ) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, shellX d t ξ < 0 → m.symbol ξ = 0) :
    (closedShellSymbol t).operator volume * m.operator volume = m.operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change {ξ | 0 ≤ shellX d t ξ}.indicator (fun _ => (1 : ℂ)) ξ * m.symbol ξ = _
  by_cases hξ : 0 ≤ shellX d t ξ
  · rw [indicator_of_mem hξ, one_mul]
  · rw [indicator_of_notMem hξ, hm ξ (lt_of_not_ge hξ), mul_zero]

theorem shellSupportedSymbol_norm_sq_integrable (t : ℝ) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, shellX d t ξ < 0 → m.symbol ξ = 0) :
    Integrable (fun ξ => ‖m.symbol ξ‖ ^ 2) := by
  apply boundedSymbol_norm_sq_integrable_of_support m (frozenFrequencyRadius 0 ((d : ℝ) / 2) t)
  intro ξ hξ
  apply hm ξ
  rw [← frozenXSymbol_zero_eq_shellX]
  apply frozenXSymbol_neg_outside
  simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ

theorem projectionSandwichDifference_rows
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (m n : BoundedSymbol (Point d)) :
    ∃ row : Point d → FreeL2 d,
      (∀ f, (m.operator volume * positionProjection Ω * n.operator volume -
        n.operator volume * positionProjection Ω * m.operator volume) f =ᵐ[volume]
          fun ξ => ⟪row ξ, f⟫_ℂ) ∧
      (∀ ξ, row ξ =ᵐ[volume] fun η => (starRingEnd ℂ)
        (m.symbol ξ * positionKernel Ω ξ η * n.symbol η -
          n.symbol ξ * positionKernel Ω ξ η * m.symbol η)) := by
  let R₁ := multiplierSandwichRow m n (positionRow Ω hfinite)
  let R₂ := multiplierSandwichRow n m (positionRow Ω hfinite)
  have hr₁ : ∀ f, (m.operator volume * positionProjection Ω * n.operator volume) f =ᵐ[volume]
      fun ξ => ⟪R₁ ξ, f⟫_ℂ := by
    simpa only [R₁, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
      multiplierSandwich_rows m n _ _ (positionProjection_rows Ω hfinite)
  have hr₂ : ∀ f, (n.operator volume * positionProjection Ω * m.operator volume) f =ᵐ[volume]
      fun ξ => ⟪R₂ ξ, f⟫_ℂ := by
    simpa only [R₂, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
      multiplierSandwich_rows n m _ _ (positionProjection_rows Ω hfinite)
  have hk₁ := multiplierSandwichRow_coeFn m n _ _ (positionRow_conj_kernel Ω hfinite)
  have hk₂ := multiplierSandwichRow_coeFn n m _ _ (positionRow_conj_kernel Ω hfinite)
  have h := operatorAddScaled_rows_kernel _ _ R₁ R₂ _ _ hr₁ hr₂ hk₁ hk₂ (-1)
  have hneg : (-1 : ℂ) • (n.operator volume * positionProjection Ω * m.operator volume) =
      -(n.operator volume * positionProjection Ω * m.operator volume) := by
    apply ContinuousLinearMap.ext
    intro f
    exact neg_one_smul ℂ ((n.operator volume * positionProjection Ω * m.operator volume) f)
  refine ⟨fun ξ => R₁ ξ - R₂ ξ, ?_, ?_⟩
  · simpa only [map_neg, map_one, hneg, neg_one_smul, sub_eq_add_neg] using h.1
  · simpa only [map_neg, map_one, neg_one_smul, neg_one_mul, sub_eq_add_neg] using h.2

theorem aestronglyMeasurable_supportedProjectionEdge_trace
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (F m n : BoundedSymbol (Point d))
    (hFm : F.operator volume * m.operator volume = m.operator volume)
    (hFn : F.operator volume * n.operator volume = n.operator volume)
    (him : Integrable (fun ξ => ‖m.symbol ξ‖ ^ 2))
    (hin : Integrable (fun ξ => ‖n.symbol ξ‖ ^ 2))
    (hcm : IsHilbertSchmidt (positionCommutator Ω m))
    (hcn : IsHilbertSchmidt (positionCommutator Ω n))
    (hE : ∀ᵐ U ∂frameAverage d, IsHilbertSchmidt ((F.operator volume).comp
      ((multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω)).comp
        (F.operator volume)))) :
    AEStronglyMeasurable (fun U : OrthogonalFrame d =>
      operatorTrace (m.operator volume *
        multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω) *
          n.operator volume * positionProjection Ω)) (frameAverage d) := by
  let P := positionProjection Ω
  let V := n.operator volume * P * m.operator volume - m.operator volume * P * n.operator volume
  let E := fun U : OrthogonalFrame d => (F.operator volume).comp
    ((multiplierCommutator (frameAngularSymbol ε r a U) P).comp (F.operator volume))
  have hV : IsHilbertSchmidt V :=
    (projection_displacement_path_hilbertSchmidt P _ _
      (boundedSymbol_operator_mul_comm volume m n) hcm hcn).1
  have hT : V.adjoint = m.conjugate.operator volume * P * n.conjugate.operator volume -
      n.conjugate.operator volume * P * m.conjugate.operator volume := by
    simp only [V, P, ContinuousLinearMap.mul_def, map_sub,
      ContinuousLinearMap.adjoint_comp, (positionProjection_selfAdjoint Ω).adjoint_eq,
      m.adjoint_operator, n.adjoint_operator, ContinuousLinearMap.comp_assoc]
  obtain ⟨row, hr, hk⟩ := projectionSandwichDifference_rows Ω hfinite m.conjugate n.conjugate
  let k (ξ η : Point d) := m.conjugate.symbol ξ * positionKernel Ω ξ η * n.conjugate.symbol η -
    n.conjugate.symbol ξ * positionKernel Ω ξ η * m.conjugate.symbol η
  have hkm : Measurable (Function.uncurry k) :=
    (((m.conjugate.measurable.comp measurable_fst).mul
      (measurable_positionKernel_joint Ω hfinite)).mul
        (n.conjugate.measurable.comp measurable_snd)).sub
    (((n.conjugate.measurable.comp measurable_fst).mul
      (measurable_positionKernel_joint Ω hfinite)).mul
        (m.conjugate.measurable.comp measurable_snd))
  have hmtrace := aestronglyMeasurable_angularCommutator_trace_pairing ε r a F F P
    (positionRow Ω hfinite) (positionKernel Ω) (positionProjection_rows Ω hfinite)
    (positionRow_conj_kernel Ω hfinite) (measurable_positionKernel_joint Ω hfinite)
    V.adjoint hV.adjoint row k (hT ▸ hr) hk hkm hE
  have hAP := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m him
  have hBP := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite n hin
  have hmF : m.operator volume * F.operator volume = m.operator volume := by
    rw [boundedSymbol_operator_mul_comm, hFm]
  have hnF : n.operator volume * F.operator volume = n.operator volume := by
    rw [boundedSymbol_operator_mul_comm, hFn]
  have ht : ∀ᵐ U ∂frameAverage d, operatorTrace (V.adjoint.adjoint * E U) =
      2 * operatorTrace (m.operator volume *
        multiplierCommutator (frameAngularSymbol ε r a U) P * n.operator volume * P) := by
    filter_upwards [hE] with U hU
    have hEU : IsHilbertSchmidt (F.operator volume *
        ((frameAngularSymbol ε r a U).operator volume * P -
          P * (frameAngularSymbol ε r a U).operator volume) * F.operator volume) := by
      simpa only [multiplierCommutator, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc] using hU
    have hs := supportedProjectionEdge_trace_symmetrized P
      ((frameAngularSymbol ε r a U).operator volume) (F.operator volume) (m.operator volume)
      (n.operator volume) (boundedSymbol_operator_mul_comm volume _ _)
      (boundedSymbol_operator_mul_comm volume _ _) hmF hFn hnF hFm hAP hBP hEU
    have hc := operatorTrace_hilbertSchmidt_mul_cyclic hV hEU
    simp only [ContinuousLinearMap.adjoint_adjoint]
    exact hc.trans (by
      simpa only [E, V, multiplierCommutator, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc] using hs.2)
  have hscale := hmtrace.const_mul ((2 : ℂ)⁻¹)
  apply hscale.congr
  filter_upwards [ht] with U hU
  rw [hU]
  simp only [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  rfl

theorem supportedProjectionEdge_average_trace_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (ε : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    (m n : BoundedSymbol (Point d))
    (hsm : ∀ ξ, shellX d t ξ < 0 → m.symbol ξ = 0)
    (hsn : ∀ ξ, shellX d t ξ < 0 → n.symbol ξ = 0)
    {Cm Cn : ℝ≥0}
    (hcm : hilbertSchmidtSq (positionCommutator Ω m) ≤
      ENNReal.ofReal ((Cm : ℝ) ^ 2 * relativeHeatMass Ω hfinite))
    (hcn : hilbertSchmidtSq (positionCommutator Ω n) ≤
      ENNReal.ofReal ((Cn : ℝ) ^ 2 * relativeHeatMass Ω hfinite)) :
    let Z := fun U : OrthogonalFrame d => m.operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω) *
        n.operator volume * positionProjection Ω
    (∀ U, IsTraceClass (Z U)) ∧
      Integrable (fun U => operatorTrace (Z U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (Z U)‖ ∂frameAverage d) ≤
        ((m.bound : ℝ) * Cn + (n.bound : ℝ) * Cm) *
          Real.sqrt (angularEdgeHeatConstant ε 0 L 1 1 T 1) *
            relativeHeatMass Ω hfinite / (2 * Real.sqrt d) := by
  let B := relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := relativeHeatMass_nonneg Ω hfinite hpos hd
  let F := closedShellSymbol (d := d) t
  let E := fun U : OrthogonalFrame d => (F.operator volume).comp
    ((multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω)).comp
      (F.operator volume))
  let Z := fun U : OrthogonalFrame d => m.operator volume *
    multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω) *
      n.operator volume * positionProjection Ω
  change (∀ U, IsTraceClass (Z U)) ∧ Integrable (fun U => operatorTrace (Z U)) _ ∧ _
  have hCm : IsHilbertSchmidt (positionCommutator Ω m) :=
    hcm.trans_lt ENNReal.ofReal_lt_top
  have hCn : IsHilbertSchmidt (positionCommutator Ω n) :=
    hcn.trans_lt ENNReal.ofReal_lt_top
  have hnCm : hilbertSchmidtNorm (positionCommutator Ω m) ≤ (Cm : ℝ) * Real.sqrt B :=
    hilbertSchmidtNorm_le_scale_sqrt Cm.coe_nonneg
      (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (sq_nonneg _) hB) hcm)
  have hnCn : hilbertSchmidtNorm (positionCommutator Ω n) ≤ (Cn : ℝ) * Real.sqrt B :=
    hilbertSchmidtNorm_le_scale_sqrt Cn.coe_nonneg
      (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (sq_nonneg _) hB) hcn)
  have hFm := closedShellSymbol_mul_supported t m hsm
  have hFn := closedShellSymbol_mul_supported t n hsn
  have hmF : m.operator volume * F.operator volume = m.operator volume := by
    rw [boundedSymbol_operator_mul_comm, hFm]
  have hnF : n.operator volume * F.operator volume = n.operator volume := by
    rw [boundedSymbol_operator_mul_comm, hFn]
  have him := shellSupportedSymbol_norm_sq_integrable t m hsm
  have hin := shellSupportedSymbol_norm_sq_integrable t n hsn
  have hAP := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m him
  have hBP := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite n hin
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hsupport : ∀ ξ, frozenXSymbol 0 ((d : ℝ) / 2) t ξ < 0 → F.symbol ξ = 0 := by
    intro ξ hξ
    apply closedShellSymbol_zero
    simpa only [frozenXSymbol_zero_eq_shellX] using hξ
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    simpa only [NNReal.coe_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using hp
  obtain ⟨hE, hiE, hnE⟩ := averaged_position_angular_edge_norm_rate Ω hfinite hpos hd
    ε 0 r a ha hr ht htT hp' F F hsupport hsupport e he
  change (∀ᵐ U ∂frameAverage d, IsHilbertSchmidt (E U)) at hE
  change Integrable (fun U => hilbertSchmidtNorm (E U)) (frameAverage d) at hiE
  change (∫ U, hilbertSchmidtNorm (E U) ∂frameAverage d) ≤
    Real.sqrt (angularEdgeHeatConstant ε 0 L 1 1 T 1) * Real.sqrt B / Real.sqrt d at hnE
  have hmtrace : AEStronglyMeasurable (fun U => operatorTrace (Z U)) (frameAverage d) :=
    aestronglyMeasurable_supportedProjectionEdge_trace Ω hfinite ε r a F m n
      hFm hFn him hin hCm hCn hE
  let C := (m.bound : ℝ) * Cn + (n.bound : ℝ) * Cm
  have hC : 0 ≤ C := add_nonneg (mul_nonneg m.bound.coe_nonneg Cn.coe_nonneg)
    (mul_nonneg n.bound.coe_nonneg Cm.coe_nonneg)
  have hpoint : ∀ᵐ U ∂frameAverage d,
      ‖operatorTrace (Z U)‖ ≤ (C * Real.sqrt B / 2) * hilbertSchmidtNorm (E U) := by
    filter_upwards [hE] with U hU
    have hEU : IsHilbertSchmidt (F.operator volume *
        ((frameAngularSymbol ε r a U).operator volume * positionProjection Ω -
          positionProjection Ω * (frameAngularSymbol ε r a U).operator volume) *
            F.operator volume) := by
      simpa only [E, multiplierCommutator, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc] using hU
    have h := supportedProjectionEdge_trace_norm_le (positionProjection Ω)
      ((frameAngularSymbol ε r a U).operator volume) (F.operator volume) (m.operator volume)
      (n.operator volume) (boundedSymbol_operator_mul_comm volume _ _)
      (boundedSymbol_operator_mul_comm volume _ _) hmF hFn hnF hFm
      (boundedSymbol_operator_mul_comm volume m n) hAP hBP hCm hCn hEU
    have hn : ‖m.operator volume‖ * hilbertSchmidtNorm (positionCommutator Ω n) +
        ‖n.operator volume‖ * hilbertSchmidtNorm (positionCommutator Ω m) ≤ C * Real.sqrt B := by
      exact (add_le_add
        (mul_le_mul (m.norm_operator_le volume) hnCn (hilbertSchmidtNorm_nonneg _)
          m.bound.coe_nonneg)
        (mul_le_mul (n.norm_operator_le volume) hnCm (hilbertSchmidtNorm_nonneg _)
          n.bound.coe_nonneg)).trans_eq (by dsimp only [C]; ring)
    have hbound := h.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (hilbertSchmidtNorm_nonneg _)) (by norm_num))
    have hEeq : F.operator volume *
        ((frameAngularSymbol ε r a U).operator volume * positionProjection Ω -
          positionProjection Ω * (frameAngularSymbol ε r a U).operator volume) *
            F.operator volume = E U := by
      simp only [E, multiplierCommutator, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc]
    rw [hEeq] at hbound
    change ‖operatorTrace (Z U)‖ ≤ hilbertSchmidtNorm (E U) * (C * Real.sqrt B) / 2 at hbound
    exact hbound.trans_eq (by ring)
  have hi : Integrable (fun U => operatorTrace (Z U)) (frameAverage d) :=
    (hiE.const_mul (C * Real.sqrt B / 2)).mono' hmtrace hpoint
  refine ⟨?_, hi, ?_⟩
  · intro U
    exact (projectionEdge_trace_antisymmetric (positionProjection Ω)
      ((frameAngularSymbol ε r a U).operator volume) (m.operator volume) (n.operator volume)
      (boundedSymbol_operator_mul_comm volume _ _) (boundedSymbol_operator_mul_comm volume _ _)
      hAP hBP).1
  · have h := integral_mono_ae hi.norm (hiE.const_mul (C * Real.sqrt B / 2)) hpoint
    rw [integral_const_mul] at h
    apply h.trans ((mul_le_mul_of_nonneg_left hnE (by positivity : 0 ≤ C * Real.sqrt B / 2)).trans_eq ?_)
    calc
      _ = C * Real.sqrt (angularEdgeHeatConstant ε 0 L 1 1 T 1) * Real.sqrt B ^ 2 /
          (2 * Real.sqrt d) := by ring
      _ = _ := by rw [Real.sq_sqrt hB]

end HighDimensionalNeumannPolya
