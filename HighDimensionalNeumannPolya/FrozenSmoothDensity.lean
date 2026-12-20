module

public import HighDimensionalNeumannPolya.SmoothDensityLaw
public import HighDimensionalNeumannPolya.AlmostAnalyticIntegratedDerivative
public import HighDimensionalNeumannPolya.CutoffPolynomialFourierApproximation
public import HighDimensionalNeumannPolya.FrozenSymbols
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A single fixed even profile, its translated and rescaled laws, and
the exact derivative integrals used in both averaging arguments. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff NNReal
namespace HighDimensionalNeumannPolya

def frozenBump (x : ℝ) := Real.smoothTransition (2 - 8*x^2)

theorem frozenBump_smooth : ContDiff ℝ ∞ frozenBump :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem frozenBump_nonneg (x : ℝ) : 0 ≤ frozenBump x := Real.smoothTransition.nonneg _

theorem frozenBump_support : Function.support frozenBump ⊆ Icc (-(1:ℝ)/2) (1/2) := by
  intro x hx
  by_contra h
  apply hx
  apply Real.smoothTransition.zero_of_nonpos
  rcases not_and_or.mp (show ¬ (-(1:ℝ)/2 ≤ x ∧ x ≤ 1/2) from h) with h|h
  · nlinarith [sq_nonneg (x+1/2)]
  · nlinarith [sq_nonneg (x-1/2)]

theorem frozenBump_integrable : Integrable frozenBump :=
  frozenBump_smooth.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc frozenBump_support)

theorem frozenBump_mass : 0 < ∫ x, frozenBump x :=
  integral_pos_of_integrable_nonneg_ne_zero frozenBump_smooth.continuous frozenBump_integrable
    frozenBump_nonneg (x := 0) ((Real.smoothTransition.pos_of_pos (by norm_num :
      0 < 2 - 8 * (0:ℝ)^2))).ne'

def frozenProfile (x : ℝ) := (∫ y, frozenBump y)⁻¹ * frozenBump x

theorem frozenProfile_smooth : ContDiff ℝ ∞ frozenProfile :=
  contDiff_const.mul frozenBump_smooth

theorem frozenProfile_nonneg (x : ℝ) : 0 ≤ frozenProfile x :=
  mul_nonneg (inv_nonneg.mpr frozenBump_mass.le) (frozenBump_nonneg x)

theorem frozenProfile_even (x : ℝ) : frozenProfile (-x) = frozenProfile x := by
  simp only [frozenProfile, frozenBump, neg_sq]

theorem frozenProfile_zero {x : ℝ} (h : 1/2 < |x|) : frozenProfile x = 0 := by
  have hz : frozenBump x = 0 := by
    by_contra hn
    exact h.not_ge (abs_le.mpr (by simpa only [mem_Icc, neg_div] using frozenBump_support hn))
  rw [frozenProfile, hz, mul_zero]

theorem frozenProfile_integral : (∫ x, frozenProfile x) = 1 := by
  unfold frozenProfile
  rw [integral_const_mul, inv_mul_cancel₀ frozenBump_mass.ne']

def frozenDensity (δ b x : ℝ) := δ⁻¹ * frozenProfile ((x-b)/δ)

variable {δ : ℝ}

theorem frozenDensity_smooth (δ b : ℝ) : ContDiff ℝ ∞ (frozenDensity δ b) :=
  contDiff_const.mul (frozenProfile_smooth.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem frozenDensity_nonneg (hδ : 0 < δ) (b x : ℝ) : 0 ≤ frozenDensity δ b x :=
  mul_nonneg (inv_nonneg.mpr hδ.le) (frozenProfile_nonneg _)

theorem frozenDensity_reflect (δ b x : ℝ) : frozenDensity δ (-b) (-x) = frozenDensity δ b x := by
  rw [frozenDensity, frozenDensity, ← neg_sub', neg_div, frozenProfile_even]

theorem frozenDensity_abs (hδ : 0 < δ) (b : ℝ) {x : ℝ}
    (h : frozenDensity δ b x ≠ 0) : |x-b| ≤ δ/2 := by
  by_contra! hx
  have hh : 1/2 < |(x-b)/δ| := by
    rw [abs_div, abs_of_pos hδ, lt_div_iff₀ hδ]
    linarith only [hx]
  exact h (by rw [frozenDensity, frozenProfile_zero hh, mul_zero])

theorem frozenDensity_support (hδ : 0 < δ) (b : ℝ) :
    tsupport (frozenDensity δ b) ⊆ Icc (b-δ/2) (b+δ/2) := by
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  obtain ⟨h₁, h₂⟩ := abs_le.mp (frozenDensity_abs hδ b (x := x) hx)
  exact ⟨by linarith, by linarith⟩

theorem frozenDensity_compact (hδ : 0 < δ) (b : ℝ) :
    HasCompactSupport (frozenDensity δ b) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (frozenDensity_support hδ b)

theorem frozenDensity_integrable (hδ : 0 < δ) (b : ℝ) : Integrable (frozenDensity δ b) :=
  (frozenDensity_smooth _ _).continuous.integrable_of_hasCompactSupport (frozenDensity_compact hδ b)

theorem frozenDensity_integral (hδ : 0 < δ) (b : ℝ) : (∫ x, frozenDensity δ b x) = 1 := by
  unfold frozenDensity
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => frozenProfile (x/δ)) b,
    Measure.integral_comp_div frozenProfile δ, frozenProfile_integral, abs_of_pos hδ, smul_eq_mul,
    mul_one, inv_mul_cancel₀ hδ.ne']

theorem frozenDensity_probability (hδ : 0 < δ) (b : ℝ) :
    IsProbabilityMeasure (densityLaw (frozenDensity δ b)) :=
  densityLaw_probability (frozenDensity_integrable hδ b)
    (frozenDensity_nonneg hδ b) (frozenDensity_integral hδ b)

theorem frozenDensity_ae (hδ : 0 < δ) (b : ℝ) :
    ∀ᵐ x ∂densityLaw (frozenDensity δ b), |x-b| ≤ δ/2 :=
  densityLaw_supported (frozenDensity_smooth _ _).continuous.measurable
    (s := {x | |x-b| ≤ δ/2}) (fun _ => frozenDensity_abs hδ b)

end HighDimensionalNeumannPolya
