module

public import HighDimensionalNeumannPolya.ConditionalLaw
public import HighDimensionalNeumannPolya.RowLineCount
public import HighDimensionalNeumannPolya.RowLineWeak

/-! The two one-row estimates under the common product measure. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace HighDimensionalNeumannPolya

variable {H P : Type} [MeasurableSpace P] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {μ : Measure P} [IsProbabilityMeasure μ]
  {A : P → H →L[ℂ] H} {δ b κ h σ : ℝ}

structure ConditionalRow (A : P → H →L[ℂ] H) (s : ConditionalLaw μ δ b) (κ h σ : ℝ) : Prop where
  measurable : Measurable A
  self : ∀ p, IsSelfAdjoint (A p)
  signed : ∀ᵐ p ∂μ, Nonempty (RowLine (fun x => A (s.draw p x)) δ b κ h σ)

namespace ConditionalRow
variable {s : ConditionalLaw μ δ b} (r : ConditionalRow A s κ h σ)

include r in
omit [IsProbabilityMeasure μ] in
theorem unit : ∀ᵐ p ∂μ, IsUnit (A p) := by
  apply s.ae (r.measurable Units.isOpen.measurableSet)
  filter_upwards [r.signed] with p hp
  exact hp.some.unit

include r in
theorem weak : WeakCompression μ A (singleStripConstant * lineDensityCost δ b κ h) := by
  refine ⟨r.measurable,r.self,?_⟩
  intro K _ _ _ _ C a ha
  have hi : Integrable (fun x => stripTrace (compressedResolvent (A x) C) a) μ := by
    simpa only [one_mul] using integrable_stripTrace μ r.measurable r.self C
      (integrable_const (1:ℝ)) ha.le
  apply s.integral_le hi
  filter_upwards [r.signed] with p hp
  exact hp.some.weak.budget K C a ha

include r in
theorem count {Y : H →L[ℂ] H} (hy : IsSelfAdjoint Y) (q i : Bool) :
    (∫ p, |(finiteMatrixNegativeCountWithInclusion q (A p-Y) : ℝ) -
        finiteMatrixNegativeCountWithInclusion i (A p)| ∂μ) ≤
      rowCountConstant * lineDensityCost δ b κ h * traceNorm Y := by
  have hi : Integrable (fun p => |(finiteMatrixNegativeCountWithInclusion q (A p-Y) : ℝ) -
        finiteMatrixNegativeCountWithInclusion i (A p)|) μ := by
    simpa only [one_mul,Pi.sub_apply] using integrable_density_finiteMatrixCount_difference μ q i
      (r.measurable.sub (measurable_const (a:=Y))) r.measurable
      (fun p => (r.self p).sub hy) r.self (integrable_const (1:ℝ))
  apply s.integral_le hi
  filter_upwards [r.signed] with p hp
  exact hp.some.count hy q i

end ConditionalRow
end HighDimensionalNeumannPolya
