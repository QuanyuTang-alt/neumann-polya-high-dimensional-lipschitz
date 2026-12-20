module

public import HighDimensionalNeumannPolya.TraceDistribution

/-! Interchange of scalar testing and integration on a common spectral
window. The tests in these lemmas need only be Borel and bounded. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace HighDimensionalNeumannPolya.TraceDistribution

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} (D : TraceDistribution)

theorem measurable_eval {f : α → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun t => D.eval (f t)) :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := D.spectral)).measurable.sub
    (hf.stronglyMeasurable.integral_prod_right' (ν := D.classical)).measurable

def mass (D : TraceDistribution) := D.spectral.real univ + D.classical.real univ

theorem mass_nonneg : 0 ≤ D.mass := add_nonneg measureReal_nonneg measureReal_nonneg

theorem abs_eval_le {f : ℝ → ℝ} {M : ℝ} (hb : ∀ y, |f y| ≤ M) :
    |D.eval f| ≤ D.mass * M := by
  have h (μ : Measure ℝ) [IsFiniteMeasure μ] : |∫ y, f y ∂μ| ≤ μ.real univ * M := by
    rw [← Real.norm_eq_abs, ← setIntegral_univ, mul_comm]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) (fun y _ => by
      rw [Real.norm_eq_abs]; exact hb y)
  rw [mass, eval, add_mul]
  exact (abs_sub _ _).trans (add_le_add (h D.spectral) (h D.classical))

theorem eval_integral [IsFiniteMeasure ν] {f : α → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) {M : ℝ} (hb : ∀ t y, |f t y| ≤ M) :
    Integrable (fun t => D.eval (f t)) ν ∧
      (∫ t, D.eval (f t) ∂ν) = D.eval (fun y => ∫ t, f t y ∂ν) := by
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Integrable (Function.uncurry f) (ν.prod μ) :=
    Integrable.of_bound hf.aestronglyMeasurable M
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z.1 z.2)
  have h₁ := (hi D.spectral).integral_prod_left
  have h₂ := (hi D.classical).integral_prod_left
  refine ⟨h₁.sub h₂, ?_⟩
  rw [eval, ← integral_integral_swap (hi D.spectral), ← integral_integral_swap (hi D.classical)]
  exact integral_sub h₁ h₂

theorem eval_count_integral [IsFiniteMeasure ν] {l : α → ℝ} (hl : Measurable l) :
    Integrable (fun t => D.count (l t)) ν ∧
      (∫ t, D.count (l t) ∂ν) =
        D.eval (fun y => ∫ t, if l t < y then (1:ℝ) else 0 ∂ν) := by
  simp_rw [count_eq]
  exact D.eval_integral (f := fun t y => if l t < y then (1:ℝ) else 0)
    (measurable_const.ite (measurableSet_lt (hl.comp measurable_fst) measurable_snd)
      measurable_const) (M := 1) (fun _ _ => by split <;> norm_num)

end HighDimensionalNeumannPolya.TraceDistribution
