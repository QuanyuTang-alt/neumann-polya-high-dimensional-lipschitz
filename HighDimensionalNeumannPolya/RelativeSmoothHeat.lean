module

public import HighDimensionalNeumannPolya.RelativeSmoothTrace

/-!
The complete smooth relative trace is bounded by the actual heat mass.
The constants depend only on the scalar test and scalar root bounds.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem shellWaveRemainder_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {w : ℝ → ℂ} (hw : Integrable w) :
    ‖shellWaveRemainder Ω hfinite hpos hd h hk hroot t ht ht1 w‖ ≤
      ((∫ u, ‖w u‖) / 2) * shellBlockPerturbationHeatConstant C *
        relativeHeatMass Ω hfinite := by
  have hb := shellBlockPerturbation_heat_le Ω hfinite hpos h hk hroot hd ht ht1
  have hn := hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (shellBlockPerturbationHeatConstant_nonneg C)
      (relativeHeatMass_nonneg Ω hfinite hpos hd)) hb
  rw [hilbertSchmidtNorm_sq] at hn
  apply (weightedWaveRemainder_norm_le hw (shellBlockFree_selfAdjoint h hk t)
    (shellBlockPerturbation_selfAdjoint Ω h hk t)
    (shellBlockPerturbation_isHilbertSchmidt Ω hfinite hpos hd h hk hroot ht ht1)).trans
  calc
    _ = ((∫ u, ‖w u‖) / 2) *
        (hilbertSchmidtSq (shellBlockPerturbation Ω h hk t)).toReal := by ring
    _ ≤ ((∫ u, ‖w u‖) / 2) *
        (shellBlockPerturbationHeatConstant C * relativeHeatMass Ω hfinite) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

theorem shellWaveCorrection_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {w : ℝ → ℂ} (hw : Integrable w) :
    ‖shellWaveCorrection Ω hfinite hpos hd h hk hroot t ht ht1 w‖ ≤
      ((∫ u, ‖w u‖) / 2) *
        Real.sqrt (4 * shellNumeratorCommutatorHeatConstant C) *
        Real.sqrt (shellBlockPerturbationHeatConstant C) * relativeHeatMass Ω hfinite := by
  let B := relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hE := shellBlockPerturbation_heat_le Ω hfinite hpos h hk hroot hd ht ht1
  have hC := shellBlockFreeCommutator_heat_le Ω hfinite hpos hd h hk ht ht1
  have hnE := hilbertSchmidtNorm_le_sqrt_product (shellBlockPerturbationHeatConstant_nonneg C)
    (hilbertSchmidtNorm_sq_le_of_bound
      (mul_nonneg (shellBlockPerturbationHeatConstant_nonneg C) hB) hE)
  have hC₀ : 0 ≤ 4 * shellNumeratorCommutatorHeatConstant C :=
    mul_nonneg (by norm_num) (shellNumeratorCommutatorHeatConstant_nonneg C)
  have hnC := hilbertSchmidtNorm_le_sqrt_product hC₀
    (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg hC₀ hB) hC)
  apply (weightedWaveCorrection_norm_le hw (shellBlockFree_selfAdjoint h hk t)
    (shellBlockFreeCommutator_isHilbertSchmidt Ω hfinite hpos hd h hk ht ht1)
    (shellBlockPerturbation_isHilbertSchmidt Ω hfinite hpos hd h hk hroot ht ht1)).trans
  calc
    _ = ((∫ u, ‖w u‖) / 2) *
        (hilbertSchmidtNorm (shellBlockFree h hk t * positionBlockProjection Ω -
          positionBlockProjection Ω * shellBlockFree h hk t) *
          hilbertSchmidtNorm (shellBlockPerturbation Ω h hk t)) := by ring
    _ ≤ ((∫ u, ‖w u‖) / 2) *
        ((Real.sqrt (4 * shellNumeratorCommutatorHeatConstant C) * Real.sqrt B) *
          (Real.sqrt (shellBlockPerturbationHeatConstant C) * Real.sqrt B)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hnC hnE (hilbertSchmidtNorm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by ring_nf; rw [Real.sq_sqrt hB]; ring

def smoothTraceHeatConstant (b L I C : ℝ) : ℝ :=
  b * (insideFirstThreeHeatConstant C 0 + insideDoubleMainHeatConstant 0) +
    L * (insideDoubleErrorHeatConstant C + shellNumeratorCommutatorHeatConstant C) +
    (I / 2) * (Real.sqrt (4 * shellNumeratorCommutatorHeatConstant C) *
      Real.sqrt (shellBlockPerturbationHeatConstant C) + shellBlockPerturbationHeatConstant C)

theorem shellSmoothRelativeTrace_heat_le_of_bounds {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (b L : ℝ≥0) (hb : ∀ x, ‖deriv f x‖ ≤ b)
    (hLip : ∀ x y, ‖deriv f x - deriv f y‖ ≤ (L : ℝ) * |x - y|) :
    ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
      (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal)),
      0 < volume (Ω : Set (Point d)) →
      ∀ (k : ℝ → ℝ) (C : ℝ) (h : HasEdgeBounds k C 0) (hk : Measurable k),
      (∀ x, |k x| ≤ Real.sqrt x) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        IsTraceClass (shellSmoothRelativeOperator Ω f h hk t) ∧
        ‖operatorTrace (shellSmoothRelativeOperator Ω f h hk t)‖ ≤
          smoothTraceHeatConstant b L (∫ u, ‖smoothTestFourierWeight hf hcomp u‖) C *
            relativeHeatMass Ω hfinite := by
  intro d hd Ω hfinite hpos k C h hk hroot t ht ht1
  have hi := shellInsideLinearTerm_heat_le Ω hfinite hpos hd
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable hf' b hb L.coe_nonneg hLip
    h hk hroot ht ht1
  have hc := shellCrossLinearTerm_trace_heat_le Ω hfinite hpos hd
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable b hb L.coe_nonneg hLip h hk ht ht1
  have hR := shellWaveRemainder_heat_le Ω hfinite hpos hd h hk hroot ht ht1
    (smoothTestFourierWeight_integrable hf hcomp)
  have hC := shellWaveCorrection_heat_le Ω hfinite hpos hd h hk hroot ht ht1
    (smoothTestFourierWeight_integrable hf hcomp)
  have hnJ : ‖positionBlockProjection Ω‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun v => by simpa only [one_mul] using norm_positionBlockProjection_le Ω v)
  let R := shellWaveRemainder Ω hfinite hpos hd h hk hroot t ht ht1
    (smoothTestFourierWeight hf hcomp)
  let W := shellWaveCorrection Ω hfinite hpos hd h hk hroot t ht ht1
    (smoothTestFourierWeight hf hcomp)
  have hRtrace := traceOperator_compressed_trace_sub_norm_le 0 R hnJ
  have hCtrace := traceOperator_trace_sub_norm_le 0 W
  simp only [sub_zero] at hRtrace hCtrace
  have hRtrace := hRtrace.trans hR
  have hCtrace := hCtrace.trans hC
  have hz : operatorTrace (0 : FreeDouble d →L[ℂ] FreeDouble d) = 0 := by
    change TraceOperator.trace (0 : TraceOperator (FreeDouble d) (FreeDouble d)) = 0
    exact map_zero _
  simp only [TraceOperator.operator_zero, mul_zero, zero_mul, hz, map_zero,
    sub_zero] at hRtrace hCtrace
  have hi' : ‖operatorTrace (smoothInsideLinearTerm Ω f h hk t)‖ ≤
      (b * (insideFirstThreeHeatConstant C 0 + insideDoubleMainHeatConstant 0) +
        L * insideDoubleErrorHeatConstant C) * relativeHeatMass Ω hfinite := by
    rw [smoothInsideLinearTerm, shellTestSymbol_cfc (contDiff_infty_iff_deriv.mp hf).2.continuous b hb]
    exact hi.2
  rw [← smoothCrossLinearTerm_eq Ω hf b hb h hk t] at hc
  refine ⟨shellSmoothRelativeOperator_isTraceClass Ω hfinite hpos hd hf hcomp hf₀ hf'
    h hk hroot ht ht1, ?_⟩
  unfold shellSmoothRelativeOperator
  rw [(actualSmoothTraceExpansion Ω hfinite hpos hd hf hcomp hf₀ hf' h hk hroot t ht ht1).2]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)).trans
      ((add_le_add (add_le_add (add_le_add hi' hc) hCtrace) hRtrace).trans_eq (by
        unfold smoothTraceHeatConstant
        ring))

theorem shellSmoothRelativeTrace_heat_le {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) :
    ∃ b L : ℝ≥0, ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
      (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal)),
      0 < volume (Ω : Set (Point d)) →
      ∀ (k : ℝ → ℝ) (C : ℝ) (h : HasEdgeBounds k C 0) (hk : Measurable k),
      (∀ x, |k x| ≤ Real.sqrt x) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        IsTraceClass (shellSmoothRelativeOperator Ω f h hk t) ∧
        ‖operatorTrace (shellSmoothRelativeOperator Ω f h hk t)‖ ≤
          smoothTraceHeatConstant b L (∫ u, ‖smoothTestFourierWeight hf hcomp u‖) C *
            relativeHeatMass Ω hfinite := by
  obtain ⟨b, L, hb, hLip⟩ := smoothDerivative_bounded_lipschitz hf hcomp
  exact ⟨b, L, shellSmoothRelativeTrace_heat_le_of_bounds hf hcomp hf₀ hf' b L hb hLip⟩

end HighDimensionalNeumannPolya
