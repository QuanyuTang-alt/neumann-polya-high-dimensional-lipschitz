module

public import HighDimensionalNeumannPolya.UniversalStripConstants
public import HighDimensionalNeumannPolya.FrozenDensityDerivative
public import HighDimensionalNeumannPolya.FiniteCommonSignDirectionalCover

/-! A line common to the spectral tail, the trace perturbation, and
the almost-everywhere invertibility of each finite row. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace NNReal ContDiff
namespace HighDimensionalNeumannPolya

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {δ b κ h σ : ℝ}

structure RowLine (A : ℝ → H →L[ℂ] H) (δ b κ h σ : ℝ) where
  L : ℂ → H →L[ℂ] H
  positive : 0 < δ
  slope : 0 < κ
  height : 0 < h
  height_le : h ≤ 1
  sign : |σ| = 1
  analytic : ∀ z, AnalyticAt ℂ L z
  real_axis : ∀ x : ℝ, L x = A x
  self : ∀ x, IsSelfAdjoint (A x)
  lower : ∀ u ∈ Ioc (0:ℝ) h, ∀ s ∈ Icc (b-δ) (b+δ), ∀ v,
    κ * u * ‖v‖ ^ 2 ≤ σ * (⟪v, L ((s:ℂ) + Complex.I * u) v⟫_ℂ).im

def lineDensityCost (δ b κ h : ℝ) :=
  (κ*h)⁻¹ * scaledDensityDerivativeCost (fun x => (frozenDensity δ b x : ℂ)) 2 h

theorem frozenDensity_inner (hδ : 0 < δ) (b : ℝ) :
    tsupport (frozenDensity δ b) ⊆ Ioo (b-δ) (b+δ) :=
  (frozenDensity_support hδ b).trans (Icc_subset_Ioo (by linarith) (by linarith))

theorem frozenDensity_endpoint (hδ : 0 < δ) (b : ℝ) :
    b-δ ∉ tsupport (frozenDensity δ b) ∧ b+δ ∉ tsupport (frozenDensity δ b) :=
  ⟨fun hx => lt_irrefl _ (frozenDensity_inner hδ b hx).1,
    fun hx => lt_irrefl _ (frozenDensity_inner hδ b hx).2⟩

theorem integral_frozen_window (hδ : 0 < δ) (b : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂densityLaw (frozenDensity δ b)) =
      ∫ x in Icc (b-δ) (b+δ), frozenDensity δ b x * f x := by
  rw [integral_densityLaw (frozenDensity_smooth _ _).continuous.measurable
    (frozenDensity_nonneg hδ b)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : frozenDensity δ b x = 0 := by
    by_contra hn
    exact hx (Ioo_subset_Icc_self (frozenDensity_inner hδ b (subset_tsupport _ hn)))
  rw [hz, zero_mul]

namespace RowLine
variable {A : ℝ → H →L[ℂ] H} (s : RowLine A δ b κ h σ)

include s in
theorem measurable : Measurable A := by
  have he : A = fun x : ℝ => s.L x := funext fun x => (s.real_axis x).symm
  rw [he]
  exact ((show Continuous s.L from continuous_iff_continuousAt.mpr fun z => (s.analytic z).continuousAt).comp
    Complex.continuous_ofReal).measurable

include s in
theorem unit [FiniteDimensional ℂ H] :
    ∀ᵐ x ∂densityLaw (frozenDensity δ b), IsUnit (A x) := by
  have hc := finiteMatrix_commonSign_real_exception_countable (A:=s.L)
    (K:=Icc (b-δ) (b+δ)) (fun _ _ => s.analytic _) s.sign s.height
    (fun u hu x hx => ⟨⟨κ*u,(mul_pos s.slope hu.1).le⟩,
      show 0 < κ*u from mul_pos s.slope hu.1,s.lower u hu x hx⟩)
  have hs := densityLaw_supported (frozenDensity_smooth δ b).continuous.measurable
    ((subset_tsupport _).trans ((frozenDensity_inner s.positive b).trans Ioo_subset_Icc_self))
  have hnull : ∀ᵐ x ∂densityLaw (frozenDensity δ b),
      x ∉ {x ∈ Icc (b-δ) (b+δ) | ¬IsUnit (s.L (x:ℂ))} := by
    have h : ∀ᵐ x ∂volume, x ∉ {x ∈ Icc (b-δ) (b+δ) | ¬IsUnit (s.L (x:ℂ))} := by
      simpa only [ae_iff,not_not,mem_ofPred_eq] using hc.measure_zero volume
    exact h.filter_mono (withDensity_absolutelyContinuous volume _).ae_le
  filter_upwards [hs,hnull] with x hx hn
  by_contra he
  exact hn ⟨hx,by rwa [s.real_axis]⟩

end RowLine
end HighDimensionalNeumannPolya
