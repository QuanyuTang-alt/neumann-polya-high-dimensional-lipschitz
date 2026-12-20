module

public import HighDimensionalNeumannPolya.InsideTraceRegularization

/-!
The complete compressed smooth functional-calculus trace has a uniform
relative regularization limit. All four expansion terms are included.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def shellSmoothRelativeOperator (Ω : Opens (Point d)) (f : ℝ → ℂ)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeDouble d →L[ℂ] FreeDouble d :=
  positionBlockProjection Ω *
    (cfc (fun z : ℂ => f z.re) (shellBlockNumerator Ω h hk t) -
      cfc (fun z : ℂ => f z.re) (shellBlockFree h hk t)) * positionBlockProjection Ω

theorem shellSmoothRelativeOperator_isTraceClass
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (shellSmoothRelativeOperator Ω f h hk t) :=
  (actualSmoothTraceExpansion Ω hfinite hpos hd hf hcomp hf₀ hf' h hk hroot t ht ht1).1

theorem complex_four_trace_difference_le (a a' b b' c c' e e' : ℂ) :
    ‖(a' - b' + c' + e') - (a - b + c + e)‖ ≤
      ‖a' - a‖ + ‖b' - b‖ + ‖c' - c‖ + ‖e' - e‖ := by
  rw [show (a' - b' + c' + e') - (a - b + c + e) =
    ((a' - a) - (b' - b) + (c' - c)) + (e' - e) by abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)

theorem shellSmoothRelativeTrace_uniform_relative_convergence {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    {β : ℝ} (hβ : 0 < β) (hzero : ∀ y, y ≤ β → deriv f y = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal)),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          ‖operatorTrace (shellSmoothRelativeOperator Ω f (regularizedRoot_edgeBounds ha)
              (FrozenTrial.cutoffRoot_continuous a).measurable t) -
            operatorTrace (shellSmoothRelativeOperator Ω f sharpRoot_edgeBounds
              Real.continuous_sqrt.measurable t)‖ ≤ ε * relativeHeatMass Ω hfinite := by
  intro ε hε
  have hη : 0 < ε / 4 := by positivity
  have hf' := hzero 0 hβ.le
  obtain ⟨δ₁, hδ₁, hconv₁⟩ := smoothInsideLinearTerm_uniform_relative_convergence
    hf hcomp hβ hzero (ε / 4) hη
  obtain ⟨δ₂, hδ₂, hconv₂⟩ := smoothCrossLinearTerm_uniform_relative_convergence
    hf hcomp hβ hzero (ε / 4) hη
  obtain ⟨δ₃, hδ₃, hconv₃⟩ := shellWaveTerms_uniform_relative_convergence
    (smoothTestFourierWeight_integrable hf hcomp)
    (smoothTestFourierWeight_norm_mul_abs_integrable hf hcomp) (ε / 4) hη
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have h₁ := hconv₁ d hd Ω hfinite hpos t ht ht1 a ha (lt_min_iff.mp haδ).1
  have h₂ := hconv₂ d hd Ω hfinite hpos t ht ht1 a ha
    (lt_min_iff.mp (lt_min_iff.mp haδ).2).1
  obtain ⟨hR, hC⟩ := hconv₃ d hd Ω hfinite hpos t ht ht1 a ha
    (lt_min_iff.mp (lt_min_iff.mp haδ).2).2
  have hC' := (traceOperator_trace_sub_norm_le _ _).trans hC
  have hnJ : ‖positionBlockProjection Ω‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun v => by simpa only [one_mul] using norm_positionBlockProjection_le Ω v)
  have hR' := (traceOperator_compressed_trace_sub_norm_le _ _ hnJ).trans hR
  unfold shellSmoothRelativeOperator
  rw [(actualSmoothTraceExpansion Ω hfinite hpos hd hf hcomp hf₀ hf'
      (regularizedRoot_edgeBounds ha) (FrozenTrial.cutoffRoot_continuous a).measurable
      (regularizedRoot_abs_le_sqrt a) t ht ht1).2,
    (actualSmoothTraceExpansion Ω hfinite hpos hd hf hcomp hf₀ hf'
      sharpRoot_edgeBounds Real.continuous_sqrt.measurable sharpRoot_abs_le_sqrt t ht ht1).2]
  exact (complex_four_trace_difference_le _ _ _ _ _ _ _ _).trans
    ((add_le_add (add_le_add (add_le_add h₁ h₂) hC') hR').trans_eq (by ring))

end HighDimensionalNeumannPolya
