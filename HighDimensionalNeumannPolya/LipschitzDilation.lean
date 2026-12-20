module

public import HighDimensionalNeumannPolya.LipschitzDomain
public import NeumannProduct.Similarity
public import HighDimensionalNeumannPolya.GaussianHeatLoss
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Section 1, scaling. The Gaussian translation formula on the whole
Euclidean space transports the heat deficit, with the same volume factor
as the domain itself. -/

@[expose] public noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace HighDimensionalNeumannPolya.LipschitzDomain
open NeumannProduct (Point Similarity)

variable {d : ℕ} (Ω : LipschitzDomain d) {s : ℝ}

def dilation (d : ℕ) {s : ℝ} (hs : 0 < s) : Similarity d :=
  ⟨LinearIsometryEquiv.refl ℝ _, s, hs, 0⟩

theorem dilation_apply (hs : 0 < s) (x : Point d) :
    (dilation d hs).homeomorph x = s • x := by
  rw [Similarity.homeomorph_apply, dilation, add_zero]
  rfl

def dilate (hs : 0 < s) : LipschitzDomain d :=
  ofSet _ ((dilation d hs).isBoundedLipschitzDomain_imageDomain Ω.domain Ω.geometric)

theorem dilate_domain (hs : 0 < s) :
    (Ω.dilate hs).domain = (dilation d hs).imageDomain Ω.domain := rfl

theorem mem_dilate (hs : 0 < s) (x : Point d) :
    s • x ∈ ((Ω.dilate hs).domain : Set (Point d)) ↔ x ∈ (Ω.domain : Set (Point d)) := by
  rw [← dilation_apply hs x]
  exact (dilation d hs).homeomorph.injective.mem_set_image

theorem domain_injective : Function.Injective (@domain d) := by
  rintro ⟨a, ha, hb, hc⟩ ⟨b, h₁, h₂, h₃⟩ (h : a = b)
  cases h
  rfl

theorem dilate_inv (hs : 0 < s) :
    (Ω.dilate hs).dilate (inv_pos.mpr hs) = Ω := by
  apply domain_injective
  apply SetLike.coe_injective
  ext x
  have h := (Ω.dilate hs).mem_dilate (inv_pos.mpr hs) (s • x)
  rw [inv_smul_smul₀ hs.ne', Ω.mem_dilate] at h
  exact h

theorem vol_dilate (hs : 0 < s) : (Ω.dilate hs).vol = s ^ d * Ω.vol :=
  (dilation d hs).measureReal_imageDomain Ω.domain

theorem W_dilate (hs : 0 < s) {E : ℝ} (hE : 0 < E) :
    (Ω.dilate hs).W E = Ω.W (s^2 * E) := by
  have hh : (s ^ 2) ^ ((d : ℝ)/2) = s ^ d := by
    rw [← Real.rpow_natCast_mul hs.le]
    rw [show ((2 : ℕ) : ℝ) * ((d : ℝ)/2) = d by push_cast; ring, Real.rpow_natCast]
  rw [W, W, Ω.vol_dilate, Real.mul_rpow (sq_nonneg s) hE.le, hh]
  ring

theorem realIndicator_dilate (hs : 0 < s) (x : Point d) :
    realIndicator (Ω.dilate hs).domain (s • x) = realIndicator Ω.domain x := by
  by_cases hx : x ∈ (Ω.domain : Set (Point d))
  · rw [realIndicator, realIndicator, Set.indicator_of_mem ((Ω.mem_dilate hs x).mpr hx),
      Set.indicator_of_mem hx]
  · rw [realIndicator, realIndicator, Set.indicator_of_notMem (mt (Ω.mem_dilate hs x).mp hx),
      Set.indicator_of_notMem hx]

theorem translationDistance_dilate (hs : 0 < s) (y : Point d) :
    indicatorTranslationDistance (Ω.dilate hs).domain (s • y) =
      s ^ d * indicatorTranslationDistance Ω.domain y := by
  have h := Measure.integral_comp_smul (volume : Measure (Point d))
    (fun x => |realIndicator (Ω.dilate hs).domain (x + s • y) -
      realIndicator (Ω.dilate hs).domain x|) s
  rw [show Module.finrank ℝ (Point d) = d from finrank_euclideanSpace_fin,
    abs_of_nonneg (by positivity), smul_eq_mul] at h
  simp_rw [← smul_add, Ω.realIndicator_dilate] at h
  rw [indicatorTranslationDistance, indicatorTranslationDistance, h,
    mul_inv_cancel_left₀ (pow_ne_zero d hs.ne')]

theorem heatDisplacement_scale (hs : 0 < s) {E : ℝ} (hE : 0 < E) (z : Point d) :
    heatDisplacement (heatTime d E hE) z =
      s • heatDisplacement (heatTime d (s^2 * E) (by positivity)) z := by
  rw [heatDisplacement, heatDisplacement, smul_smul]
  congr 1
  change Real.sqrt (2 * ((d : ℝ) / (8 * E))) =
    s * Real.sqrt (2 * ((d : ℝ) / (8 * (s^2 * E))))
  conv_rhs => lhs; rw [← Real.sqrt_sq hs.le]
  rw [← Real.sqrt_mul (sq_nonneg s)]
  congr 1
  field_simp

theorem heatDeficit_integral (E : ℝ) (hE : 0 < E) :
    (∫ z, indicatorTranslationDistance Ω.domain (heatDisplacement (heatTime d E hE) z)
        ∂stdGaussian (Point d)) = 2 * (Ω.vol * Ω.alpha E hE) := by
  rw [integral_gaussian_indicatorDistance Ω.domain Ω.volume_lt_top,
    alpha, heatLoss, mul_sub Ω.vol, mul_one, vol, mul_div_cancel₀ _ (domainVolume_pos Ω.volume_pos Ω.volume_lt_top).ne']

theorem alpha_dilate (hs : 0 < s) {E : ℝ} (hE : 0 < E) :
    (Ω.dilate hs).alpha E hE = Ω.alpha (s^2 * E) (by positivity) := by
  have h := (Ω.dilate hs).heatDeficit_integral E hE
  simp_rw [heatDisplacement_scale hs hE, Ω.translationDistance_dilate hs] at h
  rw [integral_const_mul, Ω.heatDeficit_integral _ (by positivity), Ω.vol_dilate] at h
  apply mul_left_cancel₀ (show 2 * (s^d * Ω.vol) ≠ 0 from
    (mul_pos (by norm_num) (mul_pos (pow_pos hs _) Ω.vol_pos)).ne')
  linarith only [h]

end HighDimensionalNeumannPolya.LipschitzDomain
