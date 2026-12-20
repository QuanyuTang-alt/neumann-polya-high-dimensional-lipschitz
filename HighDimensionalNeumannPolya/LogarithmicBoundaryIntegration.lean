module

public import HighDimensionalNeumannPolya.OriginalQuantumCompactTraceBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Uniform imaginary trace bounds allow a boundary limit under any
integrable density. A height times logarithmic-growth error tends
to zero, also after integration against an integrable majorant.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

theorem tendsto_density_integral_of_uniform_bound
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated]
    {ρ : α → ℝ} {F : ι → α → ℝ} {f : α → ℝ} {M : ℝ}
    (hρ : Integrable ρ μ)
    (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ)
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, |F i x| ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => ∫ x, ρ x * F i x ∂μ) l (𝓝 (∫ x, ρ x * f x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => M * |ρ x|)
  · exact hF.mono fun i hi => hρ.aestronglyMeasurable.mul hi
  · filter_upwards [hbound] with i hi
    filter_upwards [hi] with x hx
    simpa only [Real.norm_eq_abs, abs_mul, mul_comm] using
      mul_le_mul_of_nonneg_left hx (abs_nonneg (ρ x))
  · simpa only [Real.norm_eq_abs] using hρ.norm.const_mul M
  · filter_upwards [hlim] with x hx
    exact hx.const_mul (ρ x)

theorem tendsto_height_mul_one_add_abs_log :
    Tendsto (fun u : ℝ => u * (1 + |Real.log u|)) (𝓝[>] 0) (𝓝 0) := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun u : ℝ => Real.log u * u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have he : ∀ᶠ u : ℝ in 𝓝[>] 0, u * |Real.log u| = |Real.log u * u| := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [abs_mul, abs_of_pos hu, mul_comm]
  have hh := hu.add (hl.abs.congr' (he.mono fun _ h => h.symm))
  simpa only [abs_zero, add_zero, mul_add, mul_one] using hh

theorem tendsto_integral_of_height_log_majorant
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → α → E} {g : α → ℝ}
    (hg : Integrable g μ)
    (hbound : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᵐ x ∂μ,
      ‖F u x‖ ≤ u * (1 + |Real.log u|) * g x) :
    Tendsto (fun u => ∫ x, F u x ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_height_mul_one_add_abs_log.mul_const (∫ x, g x ∂μ)
  simp only [zero_mul] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hbound] with u hu
  calc
    _ ≤ ∫ x, u * (1 + |Real.log u|) * g x ∂μ :=
      norm_integral_le_of_norm_le (hg.const_mul _) hu
    _ = _ := integral_const_mul _ _

end HighDimensionalNeumannPolya
