module

public import HighDimensionalNeumannPolya.SharpHighMoment
public import HighDimensionalNeumannPolya.CappedMoment

/-! The test used to compare the lower and upper estimates is fixed before
passing to the high-dimensional limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {q T : ℝ}

theorem realTestOperator_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (A : H →L[ℂ] H) :
    realTestOperator (fun x => f x - g x) A = realTestOperator f A - realTestOperator g A := by
  have hc : Continuous (fun z : ℂ => (f z.re : ℂ)) := by fun_prop
  have hc' : Continuous (fun z : ℂ => (g z.re : ℂ)) := by fun_prop
  simp only [realTestOperator, Complex.ofReal_sub, ← cfc_sub _ _ A hc.continuousOn hc'.continuousOn]

theorem integrable_truncatedMoment (d : ℕ) (hq : 0 < q) :
    Integrable (fun ξ => truncatedMoment q (positiveShell d 0 ξ ^ 2)) := by
  have hc := (truncatedMoment_smooth q).continuous.comp ((continuous_positiveShell d 0).pow 2)
  refine (integrable_positiveShell_sq d 0).mono' hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (truncatedMoment_nonneg hq _)]
    exact truncatedMoment_le (sq_nonneg _)

theorem sharpRelative_cappedMoment (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hq : 0 < q) (hT : 0 < T) :
    sharpRelative Ω (cappedMoment q T) =
      sharpRelative Ω (truncatedMoment q) - sharpRelative Ω (truncatedMoment T) := by
  have hc (r : ℝ) (hr : 0 < r) := realTestOperator_isTraceClass
    (sharpZ_isTraceClass Ω hfinite) (sharpZ_selfAdjoint Ω) (truncatedMoment_smooth r).continuous
    (truncatedMoment_zero_nhds hr)
  unfold sharpRelative cappedMoment
  rw [realTestOperator_sub (truncatedMoment_smooth q).continuous
    (truncatedMoment_smooth T).continuous, operatorTrace_sub (hc q hq) (hc T hT),
    Complex.sub_re, integral_sub (integrable_truncatedMoment d hq) (integrable_truncatedMoment d hT)]
  ring

namespace NormalizedDomain

theorem normalized_capped_gain (X : NormalizedDomain) (hd : 4 ≤ X.d) (hq : 0 < q)
    (hq' : q ≤ 1 / 16) (hT : 1 ≤ T) :
    (1 - 16 * q) * varianceFactor X.p - momentRemainderConstant * (X.tail (Real.sqrt q) / X.B) -
      sharpHighConstant / T ≤ X.relative (cappedMoment q T) / X.B := by
  rw [relative, sharpRelative_cappedMoment X.Ω.domain X.Ω.volume_lt_top hq
    (zero_lt_one.trans_le hT), sub_div]
  exact sub_le_sub (X.normalized_truncated_gain hq hq') (X.normalized_high hd hT)

end NormalizedDomain

end HighDimensionalNeumannPolya
