module

public import HighDimensionalNeumannPolya.OriginalSignedNumerator
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
The actual spatial coefficients in the manuscript's cutoff argument.
The gradient is the Riesz representative of the Fréchet derivative.
Its vanishing on the plateau is proved by Fermat's theorem, including
plateau points which are not interior points of the plateau.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def spatialCutoffDefect (Ω : Opens (Point d)) (f : Point d → ℝ) : Set (Point d) :=
  (Ω : Set (Point d)) ∩ {x | f x ≠ 1}

structure SpatialCutoffAdmissible (Ω : Opens (Point d)) (L α : ℝ)
    (f : Point d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1
  gradient_le : ∀ x, ‖gradient f x‖ ≤ L
  defect_le : (volume (spatialCutoffDefect Ω f)).toReal ≤
    L * domainVolume (Ω : Set (Point d)) * α

def spatialCutoffError (Ω : Opens (Point d)) (f : Point d → ℝ) : Point d → ℝ :=
  (Ω : Set (Point d)).indicator (fun x => f x ^ 2 - 1)

def spatialCutoffQ0 (Ω : Opens (Point d)) (f : Point d → ℝ) : Point d → ℝ :=
  (Ω : Set (Point d)).indicator (fun x => ‖gradient f x‖ ^ 2)

def spatialCutoffQ1 (Ω : Opens (Point d)) (f : Point d → ℝ) : Point d → Point d :=
  (Ω : Set (Point d)).indicator (fun x => f x • gradient f x)

theorem continuous_gradient_of_contDiff {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp
    (hf.continuous_fderiv (by norm_num))

theorem norm_gradient_eq_fderiv (f : Point d → ℝ) (x : Point d) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
  (InnerProductSpace.toDual ℝ (Point d)).symm.norm_map _

theorem gradient_zero_on_upper_plateau {f : Point d → ℝ}
    (hf : ∀ x, f x ≤ 1) {x : Point d} (hx : f x = 1) :
    gradient f x = 0 := by
  have hm : IsLocalMax f x := Eventually.of_forall fun y => by rw [hx]; exact hf y
  rw [gradient, hm.fderiv_eq_zero, map_zero]

theorem SpatialCutoffAdmissible.measurableSet_defect {Ω : Opens (Point d)}
    {L α : ℝ} {f : Point d → ℝ} (hf : SpatialCutoffAdmissible Ω L α f) :
    MeasurableSet (spatialCutoffDefect Ω f) :=
  Ω.isOpen.measurableSet.inter (hf.smooth.continuous.measurable (measurableSet_singleton 1)).compl

theorem spatialCutoffDefect_volume_lt_top (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (f : Point d → ℝ) :
    volume (spatialCutoffDefect Ω f) < (∞ : ℝ≥0∞) :=
  (measure_mono inter_subset_left).trans_lt hfinite

theorem integrable_and_norm_integral_le_indicator_bound
    {X B : Type*} [MeasurableSpace X] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (μ : Measure X)
    {S : Set X} (hS : MeasurableSet S) (hfinite : μ S < (∞ : ℝ≥0∞))
    {g : X → B} (hg : AEStronglyMeasurable g μ) {C : ℝ}
    (hb : ∀ x, ‖g x‖ ≤ S.indicator (fun _ => C) x) :
    Integrable g μ ∧ (∫ x, ‖g x‖ ∂μ) ≤ C * (μ S).toReal := by
  have hi : Integrable (S.indicator (fun _ : X => C)) μ :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hfinite.ne)
  have hgi : Integrable g μ := hi.mono' hg (Eventually.of_forall hb)
  refine ⟨hgi, (integral_mono hgi.norm hi hb).trans_eq ?_⟩
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]
  rfl

theorem SpatialCutoffAdmissible.coefficient_bounds {Ω : Opens (Point d)}
    {L α : ℝ} {f : Point d → ℝ} (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (x : Point d) :
    |spatialCutoffError Ω f x| ≤ (spatialCutoffDefect Ω f).indicator (fun _ => 1) x ∧
    0 ≤ spatialCutoffQ0 Ω f x ∧
    spatialCutoffQ0 Ω f x ≤ (spatialCutoffDefect Ω f).indicator (fun _ => L ^ 2) x ∧
    ‖spatialCutoffQ1 Ω f x‖ ≤ (spatialCutoffDefect Ω f).indicator (fun _ => L) x ∧
    spatialCutoffError Ω f x ^ 2 ≤
      (spatialCutoffDefect Ω f).indicator (fun _ => 1) x := by
  by_cases hx : x ∈ (Ω : Set (Point d))
  · by_cases hp : f x = 1
    · have hg := gradient_zero_on_upper_plateau hf.le_one hp
      simp [spatialCutoffError, spatialCutoffQ0, spatialCutoffQ1,
        spatialCutoffDefect, hx, hp, hg]
    · have hs : x ∈ spatialCutoffDefect Ω f := ⟨hx, hp⟩
      have hsq : f x ^ 2 ≤ 1 := by nlinarith [hf.nonneg x, hf.le_one x]
      have he : |f x ^ 2 - 1| ≤ 1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hsq)]
        nlinarith [sq_nonneg (f x)]
      have hq0 := pow_le_pow_left₀ (norm_nonneg (gradient f x)) (hf.gradient_le x) 2
      have hq1 : ‖f x • gradient f x‖ ≤ L := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf.nonneg x)]
        exact (mul_le_mul_of_nonneg_left (hf.gradient_le x) (hf.nonneg x)).trans
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hf.le_one x) hL)
      simp only [spatialCutoffError, spatialCutoffQ0, spatialCutoffQ1,
        indicator_of_mem hx, indicator_of_mem hs]
      exact ⟨he, sq_nonneg _, hq0, hq1, by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) he 2⟩
  · have hs : x ∉ spatialCutoffDefect Ω f := fun h => hx h.1
    simp [spatialCutoffError, spatialCutoffQ0, spatialCutoffQ1, hx, hs]

theorem SpatialCutoffAdmissible.measurable_coefficients {Ω : Opens (Point d)}
    {L α : ℝ} {f : Point d → ℝ} (hf : SpatialCutoffAdmissible Ω L α f) :
    Measurable (spatialCutoffError Ω f) ∧ Measurable (spatialCutoffQ0 Ω f) ∧
      Measurable (spatialCutoffQ1 Ω f) := by
  have hgrad := continuous_gradient_of_contDiff hf.smooth
  exact ⟨(hf.smooth.continuous.measurable.pow_const 2 |>.sub measurable_const).indicator
    Ω.isOpen.measurableSet,
    (hgrad.measurable.norm.pow_const 2).indicator Ω.isOpen.measurableSet,
    (hf.smooth.continuous.measurable.smul hgrad.measurable).indicator Ω.isOpen.measurableSet⟩

theorem SpatialCutoffAdmissible.coefficients_integrable_and_small
    {Ω : Opens (Point d)} (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    {L α : ℝ} {f : Point d → ℝ} (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) :
    Integrable (spatialCutoffError Ω f) ∧ Integrable (spatialCutoffQ0 Ω f) ∧
    Integrable (spatialCutoffQ1 Ω f) ∧
    Integrable (fun x => spatialCutoffError Ω f x ^ 2) ∧
    (∫ x, |spatialCutoffError Ω f x|) +
      (∫ x, spatialCutoffQ0 Ω f x) +
      (∫ x, ‖spatialCutoffQ1 Ω f x‖) +
      (∫ x, spatialCutoffError Ω f x ^ 2) ≤
        (2 + L ^ 2 + L) * L * domainVolume (Ω : Set (Point d)) * α := by
  have hm := hf.measurableSet_defect
  have hfin := spatialCutoffDefect_volume_lt_top Ω hfinite f
  have hgrad := continuous_gradient_of_contDiff hf.smooth
  have he : Measurable (spatialCutoffError Ω f) :=
    (hf.smooth.continuous.measurable.pow_const 2 |>.sub measurable_const).indicator
      Ω.isOpen.measurableSet
  have hq0 : Measurable (spatialCutoffQ0 Ω f) :=
    (hgrad.measurable.norm.pow_const 2).indicator Ω.isOpen.measurableSet
  have hq1 : Measurable (spatialCutoffQ1 Ω f) :=
    (hf.smooth.continuous.measurable.smul hgrad.measurable).indicator Ω.isOpen.measurableSet
  have hb := hf.coefficient_bounds hL
  have h₁ := integrable_and_norm_integral_le_indicator_bound volume hm hfin
    he.aestronglyMeasurable (fun x => by simpa only [Real.norm_eq_abs] using (hb x).1)
  have h₂ := integrable_and_norm_integral_le_indicator_bound volume hm hfin
    hq0.aestronglyMeasurable (fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hb x).2.1] using (hb x).2.2.1)
  have h₃ := integrable_and_norm_integral_le_indicator_bound volume hm hfin
    hq1.aestronglyMeasurable (fun x => (hb x).2.2.2.1)
  have h₄ := integrable_and_norm_integral_le_indicator_bound volume hm hfin
    (g := fun x => spatialCutoffError Ω f x ^ 2) (C := 1)
    (he.pow_const 2).aestronglyMeasurable (fun x => by
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (spatialCutoffError Ω f x))] using (hb x).2.2.2.2)
  refine ⟨h₁.1, h₂.1, h₃.1, h₄.1, ?_⟩
  simp only [Real.norm_eq_abs] at h₁
  simp only [Real.norm_eq_abs, abs_pow, sq_abs] at h₄
  have h₂' : (∫ x, spatialCutoffQ0 Ω f x) ≤
      L ^ 2 * (volume (spatialCutoffDefect Ω f)).toReal := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hb _).2.1] using h₂.2
  calc
    _ ≤ 1 * (volume (spatialCutoffDefect Ω f)).toReal +
        L ^ 2 * (volume (spatialCutoffDefect Ω f)).toReal +
        L * (volume (spatialCutoffDefect Ω f)).toReal +
        1 * (volume (spatialCutoffDefect Ω f)).toReal :=
      add_le_add (add_le_add (add_le_add h₁.2 h₂') h₃.2) h₄.2
    _ = (2 + L ^ 2 + L) * (volume (spatialCutoffDefect Ω f)).toReal := by ring
    _ ≤ (2 + L ^ 2 + L) *
        (L * domainVolume (Ω : Set (Point d)) * α) :=
      mul_le_mul_of_nonneg_left hf.defect_le (by positivity)
    _ = _ := by ring

end HighDimensionalNeumannPolya
