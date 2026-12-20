module

public import HighDimensionalNeumannPolya.CoordinateResampling

/-! Disintegration by an independent coordinate replacement. It works
for arbitrary integrable real tests, including signed relative traces. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
  {δ b : ℝ}

structure ConditionalLaw (μ : Measure P) (δ b : ℝ) where
  draw : P → ℝ → P
  positive : 0 < δ
  preserving : MeasurePreserving (fun z : P × ℝ => draw z.1 z.2)
    (μ.prod (densityLaw (frozenDensity δ b))) μ

namespace ConditionalLaw
variable (s : ConditionalLaw μ δ b)

theorem integral {f : P → ℝ} (hi : Integrable f μ) :
    (∫ p, f p ∂μ) =
      ∫ p, ∫ x, f (s.draw p x) ∂densityLaw (frozenDensity δ b) ∂μ := by
  let := frozenDensity_probability s.positive b
  have h := s.preserving
  have he := integral_map h.measurable.aemeasurable
    (h.map_eq.symm ▸ hi.aestronglyMeasurable : AEStronglyMeasurable f _)
  rw [h.map_eq] at he
  exact he.trans (integral_prod _ (h.integrable_comp_of_integrable hi))

theorem integral_le {f : P → ℝ} (hi : Integrable f μ) {v : ℝ}
    (h : ∀ᵐ p ∂μ, (∫ x, f (s.draw p x) ∂densityLaw (frozenDensity δ b)) ≤ v) :
    (∫ p, f p ∂μ) ≤ v := by
  let := frozenDensity_probability s.positive b
  rw [s.integral hi]
  have hi' := (s.preserving.integrable_comp_of_integrable hi).integral_prod_left
  exact (integral_mono_ae hi' (integrable_const _) h).trans_eq (by simp)

omit [IsProbabilityMeasure μ] in
theorem ae {f : P → Prop} (hm : MeasurableSet {p | f p})
    (h : ∀ᵐ p ∂μ, ∀ᵐ x ∂densityLaw (frozenDensity δ b), f (s.draw p x)) : ∀ᵐ p ∂μ, f p := by
  let := frozenDensity_probability s.positive b
  have hp := s.preserving
  have hm' : MeasurableSet {z : P × ℝ | f (s.draw z.1 z.2)} := hp.measurable hm
  exact (ae_map_iff hp.measurable.aemeasurable hm).mpr
    ((Measure.ae_prod_iff_ae_ae hm').mpr h) |>.filter_mono (by rw [hp.map_eq])

end ConditionalLaw
end HighDimensionalNeumannPolya
