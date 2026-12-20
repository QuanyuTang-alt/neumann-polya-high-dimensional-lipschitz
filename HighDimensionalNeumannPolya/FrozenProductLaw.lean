module

public import HighDimensionalNeumannPolya.FrozenSmoothDensity
public import HighDimensionalNeumannPolya.GridIncidenceMass
public import Mathlib.MeasureTheory.Integral.Pi

/-! Independent coordinate laws on Euclidean space. The same construction
covers the nonuniform primary widths and any fixed block of equal widths. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff NNReal ENNReal
namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι]

def frozenProductDensity (δ : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i, frozenDensity (δ i) 0 (x i)

def frozenProductLaw (δ : ι → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity (fun x => ENNReal.ofReal (frozenProductDensity δ x))

theorem frozenProduct_smooth (δ : ι → ℝ) : ContDiff ℝ ∞ (frozenProductDensity δ) := by
  apply contDiff_prod (f := fun i (x : EuclideanSpace ℝ ι) => frozenDensity (δ i) 0 (x i)) (t := Finset.univ)
  intro i _
  exact (frozenDensity_smooth _ _).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).contDiff

variable {δ : ι → ℝ}

theorem frozenProduct_nonneg (hδ : ∀ i, 0 < δ i) (x : EuclideanSpace ℝ ι) :
    0 ≤ frozenProductDensity δ x :=
  Finset.prod_nonneg (fun i _ => frozenDensity_nonneg (hδ i) _ _)

theorem frozenProduct_support (hδ : ∀ i, 0 < δ i) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ Function.support (frozenProductDensity δ)) (i : ι) :
    |x i| ≤ δ i / 2 := by
  have h : frozenDensity (δ i) 0 (x i) ≠ 0 := by
    intro he
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) he)
  simpa only [sub_zero] using frozenDensity_abs (hδ i) _ h

theorem frozenProduct_compact (hδ : ∀ i, 0 < δ i) : HasCompactSupport (frozenProductDensity δ) := by
  let R := ∑ i, δ i
  have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => (hδ i).le)
  refine HasCompactSupport.of_support_subset_isCompact
    (closedCoordinateCell_compact (0 : EuclideanSpace ℝ ι) hR) ?_
  intro x hx i
  have hu : δ i ≤ R := Finset.single_le_sum (f := δ) (fun j _ => (hδ j).le)
    (Finset.mem_univ i)
  simp only [PiLp.zero_apply, sub_zero]
  exact (frozenProduct_support hδ hx i).trans (by linarith only [hu, hR])

theorem frozenProduct_integrable (hδ : ∀ i, 0 < δ i) : Integrable (frozenProductDensity δ) :=
  (frozenProduct_smooth δ).continuous.integrable_of_hasCompactSupport (frozenProduct_compact hδ)

theorem integral_euclidean_product (f : ι → ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ ι, ∏ i, f i (x i)) = ∏ i, ∫ t, f i t := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding
    (fun x : ι → ℝ => ∏ i, f i (x i))
  exact h.trans (integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ) f)

theorem frozenProduct_integral (hδ : ∀ i, 0 < δ i) : (∫ x, frozenProductDensity δ x) = 1 := by
  unfold frozenProductDensity
  rw [integral_euclidean_product (fun i => frozenDensity (δ i) 0)]
  exact Finset.prod_eq_one fun i _ => frozenDensity_integral (hδ i) 0

theorem frozenProduct_probability (hδ : ∀ i, 0 < δ i) :
    IsProbabilityMeasure (frozenProductLaw δ) := by
  constructor
  rw [frozenProductLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (frozenProduct_integrable hδ)
      (Eventually.of_forall (frozenProduct_nonneg hδ)), frozenProduct_integral hδ,
    ENNReal.ofReal_one]

theorem frozenProduct_ae (hδ : ∀ i, 0 < δ i) :
    ∀ᵐ x ∂frozenProductLaw δ, ∀ i, |x i| ≤ δ i / 2 := by
  rw [frozenProductLaw, ae_withDensity_iff (frozenProduct_smooth δ).continuous.measurable.ennreal_ofReal]
  exact Eventually.of_forall fun _ hx => frozenProduct_support hδ (fun he =>
    hx (by rw [he, ENNReal.ofReal_zero]))

def equalWidthDensity (ι : Type*) [Fintype ι] (r : ℝ) :=
  frozenProductDensity (fun _ : ι => r)

theorem equalWidthDensity_scaling (ι : Type*) [Fintype ι] (r : ℝ) :
    equalWidthDensity ι r = fun x => (r⁻¹ ^ Fintype.card ι) •
      equalWidthDensity ι 1 (r⁻¹ • x) := by
  ext x
  simp only [equalWidthDensity, frozenProductDensity, frozenDensity, sub_zero, inv_one,
    one_mul, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

end HighDimensionalNeumannPolya
