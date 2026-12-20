module

public import HighDimensionalNeumannPolya.TraceSupportLine
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! Finite spectral and free measures on a common energy range.
Each term is kept separate when applying Fubini's theorem. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace HighDimensionalNeumannPolya

structure TraceDistribution where
  spectral : Measure ℝ
  classical : Measure ℝ
  spectral_finite : IsFiniteMeasure spectral
  classical_finite : IsFiniteMeasure classical

attribute [instance] TraceDistribution.spectral_finite TraceDistribution.classical_finite

namespace TraceDistribution

def eval (D : TraceDistribution) (f : ℝ → ℝ) :=
  (∫ y, f y ∂D.spectral) - ∫ y, f y ∂D.classical

def count (D : TraceDistribution) (l : ℝ) : ℝ :=
  D.spectral.real (Ioi l) - D.classical.real (Ioi l)

theorem count_eq (D : TraceDistribution) (l : ℝ) :
    D.count l = D.eval (fun y => if l < y then 1 else 0) := by
  have he : (fun y => if l < y then (1 : ℝ) else 0) =
      (Ioi l).indicator (fun _ => (1 : ℝ)) := by
    ext
    simp [indicator]
  simp only [he, count, eval, integral_indicator measurableSet_Ioi,
    setIntegral_const, smul_eq_mul, mul_one]

end TraceDistribution

namespace TraceEigenbasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (e : TraceEigenbasis A)

theorem finite_above (hc : IsTraceClass A) {δ : ℝ} (hδ : 0 < δ) :
    {i | δ ≤ e.val i}.Finite := by
  have hs := (e.hasSum_val hc).summable.tendsto_cofinite_zero
  simpa only [not_lt] using eventually_cofinite.mp (hs.eventually (gt_mem_nhds hδ))

def highMeasure (hc : IsTraceClass A) {δ : ℝ} (hδ : 0 < δ) : Measure ℝ :=
  ∑ i ∈ (e.finite_above hc hδ).toFinset, Measure.dirac (e.val i)

instance highMeasure_finite (hc : IsTraceClass A) {δ : ℝ} (hδ : 0 < δ) :
    IsFiniteMeasure (e.highMeasure hc hδ) := by
  unfold highMeasure
  induction (e.finite_above hc hδ).toFinset using Finset.cons_induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | cons _ _ _ ih => rw [Finset.sum_cons]; infer_instance

theorem integral_highMeasure (hc : IsTraceClass A) {δ : ℝ} (hδ : 0 < δ) (f : ℝ → ℝ) :
    (∫ y, f y ∂e.highMeasure hc hδ) =
      ∑ i ∈ (e.finite_above hc hδ).toFinset, f (e.val i) := by
  rw [highMeasure, integral_finsetSum_measure (μ := fun i => Measure.dirac (e.val i)) (f := f) (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

theorem trace_eq_highMeasure (hc : IsTraceClass A) (hA : IsSelfAdjoint A)
    {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (hf : Continuous f) (hz : ∀ y < δ, f y = 0) :
    (operatorTrace (realTestOperator f A)).re = ∫ y, f y ∂e.highMeasure hc hδ := by
  have ht := realTestOperator_isTraceClass hc hA hf ((eventually_lt_nhds hδ).mono hz)
  rw [realTestOperator, ← (e.hasSum_cfc hA hf ht).tsum_eq, e.integral_highMeasure]
  refine tsum_eq_sum (fun i hi => hz _ ?_)
  by_contra! hn
  exact hi ((e.finite_above hc hδ).mem_toFinset.mpr hn)

end TraceEigenbasis

end HighDimensionalNeumannPolya
