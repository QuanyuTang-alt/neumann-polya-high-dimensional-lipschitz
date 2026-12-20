module

public import HighDimensionalNeumannPolya.BlockTraceRegularization

/-!
The uniform relative limit for the actual smooth functional calculus,
and for the two trace errors used in the compressed trace expansion.
Fourier integrability and its first moment follow from the test itself.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem smoothTestFourierWeight_norm_mul_abs_integrable {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) :
    Integrable (fun u => ‖smoothTestFourierWeight hf hcomp u‖ * |u|) :=
  angularFourierWeight_norm_mul_abs_integrable _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem traceOperator_trace_sub_norm_le (T T' : TraceOperator H H) :
    ‖TraceOperator.trace T' - TraceOperator.trace T‖ ≤ ‖T' - T‖ := by
  rw [← map_sub]
  exact norm_operatorTrace_le_traceNorm (T' - T).traceClass

theorem traceOperator_compressed_trace_sub_norm_le (T T' : TraceOperator H H)
    {J : H →L[ℂ] H} (hJ : ‖J‖ ≤ 1) :
    ‖operatorTrace (J * T'.operator * J) - operatorTrace (J * T.operator * J)‖ ≤
      ‖T' - T‖ := by
  let S := (TraceOperator.compRight J).comp (TraceOperator.compLeft J)
  have he : ∀ X : TraceOperator H H, (S X).operator = J * X.operator * J := by
    intro X
    change (TraceOperator.compRight J (TraceOperator.compLeft J X)).operator = _
    simp only [TraceOperator.compRight_operator,
      TraceOperator.compLeft_operator, ← ContinuousLinearMap.mul_def]
  rw [← he T', ← he T]
  change ‖TraceOperator.trace (S T') - TraceOperator.trace (S T)‖ ≤ _
  apply (traceOperator_trace_sub_norm_le (S T) (S T')).trans
  rw [← map_sub]
  apply (traceNorm_comp_right_le (TraceOperator.compLeft J (T' - T)).traceClass J).trans
  change ‖J‖ * ‖TraceOperator.compLeft J (T' - T)‖ ≤ _
  calc
    _ ≤ 1 * (1 * ‖T' - T‖) := by
      gcongr
      exact (traceNorm_comp_left_le (T' - T).traceClass J).trans
        (mul_le_mul_of_nonneg_right hJ (norm_nonneg (T' - T)))
    _ = _ := by ring

variable {d : ℕ}

def shellSmoothRemainder {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) (Ω : Opens (Point d))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeDouble d →L[ℂ] FreeDouble d :=
  cfc (fun z : ℂ => f z.re) (shellBlockNumerator Ω h hk t) -
    cfc (fun z : ℂ => f z.re) (shellBlockFree h hk t) -
      operatorFourierLinear (smoothTestFourierWeight hf hcomp)
        (shellBlockFree h hk t) (shellBlockPerturbation Ω h hk t)

theorem shellSmoothRemainder_eq_wave {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    shellSmoothRemainder hf hcomp Ω h hk t =
      (shellWaveRemainder Ω hfinite hpos hd h hk hroot t ht ht1
        (smoothTestFourierWeight hf hcomp)).operator := by
  rw [shellWaveRemainder_operator Ω hfinite hpos hd h hk hroot t ht ht1
    (smoothTestFourierWeight_integrable hf hcomp),
    operatorFourierTest_eq_smooth hf hcomp hf₀ hf' (shellBlockNumerator_selfAdjoint Ω h hk t),
    operatorFourierTest_eq_smooth hf hcomp hf₀ hf' (shellBlockFree_selfAdjoint h hk t)]
  rfl

theorem shellSmoothTraceErrors_uniform_relative_convergence {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ) (hd : 4 ≤ d) (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
        (hpos : 0 < volume (Ω : Set (Point d))),
        ∀ (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
          (a : ℝ) (ha : 0 < a), a < δ →
          let R₁ := shellSmoothRemainder hf hcomp Ω (regularizedRoot_edgeBounds ha)
            (FrozenTrial.cutoffRoot_continuous a).measurable t
          let R₀ := shellSmoothRemainder hf hcomp Ω sharpRoot_edgeBounds
            Real.continuous_sqrt.measurable t
          let J := positionBlockProjection Ω
          traceNorm (R₁ - R₀) ≤ ε * relativeHeatMass Ω hfinite ∧
          ‖operatorTrace (J * R₁ * J) - operatorTrace (J * R₀ * J)‖ ≤
            ε * relativeHeatMass Ω hfinite ∧
          ‖TraceOperator.trace (shellWaveCorrection Ω hfinite hpos hd
              (regularizedRoot_edgeBounds ha) (FrozenTrial.cutoffRoot_continuous a).measurable
                (regularizedRoot_abs_le_sqrt a) t ht ht1 (smoothTestFourierWeight hf hcomp)) -
            TraceOperator.trace (shellWaveCorrection Ω hfinite hpos hd sharpRoot_edgeBounds
              Real.continuous_sqrt.measurable sharpRoot_abs_le_sqrt
                t ht ht1 (smoothTestFourierWeight hf hcomp))‖ ≤
            ε * relativeHeatMass Ω hfinite := by
  intro ε hε
  obtain ⟨δ, hδ, hconv⟩ := shellWaveTerms_uniform_relative_convergence
    (smoothTestFourierWeight_integrable hf hcomp)
    (smoothTestFourierWeight_norm_mul_abs_integrable hf hcomp) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  dsimp only
  rw [shellSmoothRemainder_eq_wave hf hcomp hf₀ hf' Ω hfinite hpos hd
      (regularizedRoot_edgeBounds ha) (FrozenTrial.cutoffRoot_continuous a).measurable
        (regularizedRoot_abs_le_sqrt a) t ht ht1,
    shellSmoothRemainder_eq_wave hf hcomp hf₀ hf' Ω hfinite hpos hd
      sharpRoot_edgeBounds Real.continuous_sqrt.measurable sharpRoot_abs_le_sqrt t ht ht1]
  obtain ⟨hR, hC⟩ := hconv d hd Ω hfinite hpos t ht ht1 a ha haδ
  refine ⟨hR, ?_, (traceOperator_trace_sub_norm_le _ _).trans hC⟩
  apply (traceOperator_compressed_trace_sub_norm_le _ _ ?_).trans hR
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => by simpa only [one_mul] using norm_positionBlockProjection_le Ω v)

end HighDimensionalNeumannPolya
