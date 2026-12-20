module

public import HighDimensionalNeumannPolya.FreeLocalizedTrace
public import HighDimensionalNeumannPolya.SingleChannelTrace
public import HighDimensionalNeumannPolya.SmoothTestBound

/-!
Exact identification of the complete smooth relative trace with the
single actual numerator trace minus its classical scalar integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem shellBlockFree_compressed_cfc (Ω : Opens (Point d))
    {f : ℝ → ℂ} (hf : Continuous f) (hf₀ : f 0 = 0)
    (b : ℝ≥0) (hb : ∀ x, ‖f x‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    positionBlockProjection Ω * cfc (fun z : ℂ => f z.re) (shellBlockFree h hk t) *
        positionBlockProjection Ω =
      blockOperator (positionProjection Ω *
        (shellTestSymbol f hf.measurable b hb h hk t).operator volume * positionProjection Ω)
        0 0 0 := by
  rw [shellBlockFree_cfc hf hf₀ b hb h hk t, positionBlockProjection,
    blockOperator_mul, blockOperator_mul]
  simp only [mul_zero, zero_mul, add_zero]

theorem shellBlockFree_smooth_compressed_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    let A := positionBlockProjection Ω * cfc (fun z : ℂ => f z.re) (shellBlockFree h hk t) *
      positionBlockProjection Ω
    IsTraceClass A ∧ operatorTrace A = (domainVolume (Ω : Set (Point d)) : ℂ) *
      ∫ ξ, f (edgeProfile k .numerator (shellX d t ξ)) := by
  obtain ⟨b, hb⟩ := smoothTest_bounded hf hcomp
  have htrace := shellTest_positionMultiplier_trace Ω hfinite hf.continuous.measurable hf₀
    b hb h hk t
  dsimp only
  rw [shellBlockFree_compressed_cfc Ω hf.continuous hf₀ b hb h hk t]
  exact ⟨blockFirst_isTraceClass htrace.1, (blockFirst_trace htrace.1).trans htrace.2⟩

theorem shellSmoothRelativeTrace_eq_singleNumerator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    operatorTrace (shellSmoothRelativeOperator Ω f h hk t) =
      operatorTrace (cfc (fun z : ℂ => f z.re) (wholeSpaceNumerator Ω .inside h hk t)) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, f (edgeProfile k .numerator (shellX d t ξ)) := by
  let J := positionBlockProjection Ω
  let A := cfc (fun z : ℂ => f z.re) (shellBlockNumerator Ω h hk t)
  let B : FreeDouble d →L[ℂ] FreeDouble d :=
    cfc (fun z : ℂ => f z.re) (shellBlockFree (d := d) h hk t)
  have hA : IsTraceClass (J * A * J) ∧ operatorTrace (J * A * J) =
      operatorTrace (cfc (fun z : ℂ => f z.re) (wholeSpaceNumerator Ω .inside h hk t)) :=
    shellBlockNumerator_smooth_compressed_trace Ω hfinite hpos hd h hk hroot ht ht1
      hf hcomp hf₀ hf'
  have hB : IsTraceClass (J * B * J) ∧ operatorTrace (J * B * J) =
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ, f (edgeProfile k .numerator (shellX d t ξ)) :=
    shellBlockFree_smooth_compressed_trace Ω hfinite hf hcomp hf₀ h hk t
  have he : shellSmoothRelativeOperator Ω f h hk t = J * A * J - J * B * J := by
    change J * (A - B) * J = _
    exact (congrArg (fun T : FreeDouble d →L[ℂ] FreeDouble d => T * J)
      (mul_sub J A B)).trans (sub_mul (J * A) (J * B) J)
  exact (congrArg operatorTrace he).trans
    ((operatorTrace_sub_of_isTraceClass hA.1 hB.1).trans
      (congrArg₂ (fun x y : ℂ => x - y) hA.2 hB.2))

theorem singleNumerator_smooth_trace_heat_le {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) :
    ∃ b L : ℝ≥0, ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
      (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal)),
      0 < volume (Ω : Set (Point d)) →
      ∀ (k : ℝ → ℝ) (C : ℝ) (h : HasEdgeBounds k C 0) (hk : Measurable k),
      (∀ x, |k x| ≤ Real.sqrt x) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        IsTraceClass (cfc (fun z : ℂ => f z.re) (wholeSpaceNumerator Ω .inside h hk t)) ∧
        ‖operatorTrace (cfc (fun z : ℂ => f z.re) (wholeSpaceNumerator Ω .inside h hk t)) -
          (domainVolume (Ω : Set (Point d)) : ℂ) *
            ∫ ξ, f (edgeProfile k .numerator (shellX d t ξ))‖ ≤
          smoothTraceHeatConstant b L (∫ u, ‖smoothTestFourierWeight hf hcomp u‖) C *
            relativeHeatMass Ω hfinite := by
  obtain ⟨b, L, hbound⟩ := shellSmoothRelativeTrace_heat_le hf hcomp hf₀ hf'
  refine ⟨b, L, ?_⟩
  intro d hd Ω hfinite hpos k C h hk hroot t ht ht1
  refine ⟨wholeSpaceNumerator_inside_smooth_isTraceClass Ω hfinite hpos hd h hk hroot ht ht1
    hf hcomp hf₀ hf', ?_⟩
  rw [← shellSmoothRelativeTrace_eq_singleNumerator Ω hfinite hpos hd hf hcomp hf₀ hf'
    h hk hroot ht ht1]
  exact (hbound d hd Ω hfinite hpos k C h hk hroot t ht ht1).2

end HighDimensionalNeumannPolya
