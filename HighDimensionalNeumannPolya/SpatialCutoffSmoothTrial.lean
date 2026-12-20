module

public import HighDimensionalNeumannPolya.SpatialCutoffOperators
public import HighDimensionalNeumannPolya.FrozenTrial

/-!
Multiplication by the manuscript's real smooth cutoff on actual smooth
Neumann trials. The weak product gradient is derived from the classical
product rule and integration by parts against the actual test functions.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def spatialCutoffValueSymbol (hf : SpatialCutoffAdmissible Ω L α f) :
    BoundedSymbol (Point d) where
  symbol x := (f x : ℂ)
  measurable := Complex.measurable_ofReal.comp hf.smooth.continuous.measurable
  bound := 1
  norm_le x := by
    change ‖(f x : ℂ)‖ ≤ (1 : ℝ)
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf.nonneg x)]
      using hf.le_one x

def spatialCutoffDerivativeSymbol (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (i : Fin d) : BoundedSymbol (Point d) where
  symbol x := (_root_.gradient f x i : ℂ)
  measurable := Complex.measurable_ofReal.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
      (continuous_gradient_of_contDiff hf.smooth)).measurable
  bound := ⟨L, hL⟩
  norm_le x := by
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le (_root_.gradient f x) i).trans (hf.gradient_le x)

def spatialCutoffProduct (f : Point d → ℝ) (u : Point d → ℂ) (x : Point d) : ℂ :=
  (f x : ℂ) * u x

theorem coordinateDeriv_realCutoff (hf : ContDiff ℝ 1 f) (i : Fin d) (x : Point d) :
    coordinateDeriv (fun y => (f y : ℂ)) i x = (_root_.gradient f x i : ℂ) := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x (hf.differentiable (by norm_num) x).hasFDerivAt
  change HasFDerivAt (fun y => (f y : ℂ)) _ x at hd
  have hg : fderiv ℝ f x (EuclideanSpace.single i 1) = _root_.gradient f x i := by
    rw [← inner_gradient_left]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rw [coordinateDeriv, hd.fderiv, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, hg]

theorem coordinateDeriv_spatialCutoffProduct
    (hf : ContDiff ℝ 1 f) {u : Point d → ℂ} (hu : ContDiff ℝ 1 u)
    (i : Fin d) (x : Point d) :
    coordinateDeriv (spatialCutoffProduct f u) i x =
      (f x : ℂ) * coordinateDeriv u i x + (_root_.gradient f x i : ℂ) * u x := by
  have hc : ContDiff ℝ 1 (fun y => (f y : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hd := ((hc.differentiable (by norm_num) x).hasFDerivAt).mul
    ((hu.differentiable (by norm_num) x).hasFDerivAt)
  change HasFDerivAt (spatialCutoffProduct f u) _ x at hd
  rw [coordinateDeriv, hd.fderiv]
  change (f x : ℂ) * coordinateDeriv u i x +
    u x * coordinateDeriv (fun y => (f y : ℂ)) i x = _
  rw [coordinateDeriv_realCutoff hf]
  ring

theorem spatialCutoffProduct_memLp (hf : SpatialCutoffAdmissible Ω L α f)
    {u : Point d → ℂ} (hu : MemLp u 2 (volume.restrict (Ω : Set (Point d)))) :
    MemLp (spatialCutoffProduct f u) 2 (volume.restrict (Ω : Set (Point d))) := by
  apply hu.of_le_mul (c := 1)
  · exact (spatialCutoffValueSymbol hf).measurable.aestronglyMeasurable.mul
      hu.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    change ‖(f x : ℂ) * u x‖ ≤ 1 * ‖u x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((spatialCutoffValueSymbol hf).norm_le x) (norm_nonneg _)

theorem spatialCutoffProduct_derivative_memLp (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) {u : Point d → ℂ} (hu : ContDiff ℝ 1 u)
    (h₀ : MemLp u 2 (volume.restrict (Ω : Set (Point d))))
    (h₁ : ∀ i, MemLp (coordinateDeriv u i) 2 (volume.restrict (Ω : Set (Point d))))
    (i : Fin d) :
    MemLp (coordinateDeriv (spatialCutoffProduct f u) i) 2
      (volume.restrict (Ω : Set (Point d))) := by
  have ha := spatialCutoffProduct_memLp hf (h₁ i)
  have hb : MemLp (fun x => (_root_.gradient f x i : ℂ) * u x) 2
      (volume.restrict (Ω : Set (Point d))) := by
    apply h₀.of_le_mul (c := L)
    · exact (spatialCutoffDerivativeSymbol hf hL i).measurable.aestronglyMeasurable.mul
        h₀.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((spatialCutoffDerivativeSymbol hf hL i).norm_le x) (norm_nonneg _)
  exact (memLp_congr_ae (Filter.Eventually.of_forall fun x =>
    (coordinateDeriv_spatialCutoffProduct (hf.smooth.of_le (by simp)) hu i x))).mpr
      (ha.add hb)

def spatialCutoffSmoothTrial (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) {u : Point d → ℂ} (hu : ContDiff ℝ 1 u)
    (h₀ : MemLp u 2 (volume.restrict (Ω : Set (Point d))))
    (h₁ : ∀ i, MemLp (coordinateDeriv u i) 2 (volume.restrict (Ω : Set (Point d)))) :
    Sobolev Ω :=
  ofSmooth ((Complex.ofRealCLM.contDiff.comp (hf.smooth.of_le (by simp))).mul hu)
    (spatialCutoffProduct_memLp hf h₀)
    (spatialCutoffProduct_derivative_memLp hf hL hu h₀ h₁)

theorem spatialCutoffSmoothTrial_value (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) {u : Point d → ℂ} (hu : ContDiff ℝ 1 u)
    (h₀ : MemLp u 2 (volume.restrict (Ω : Set (Point d))))
    (h₁ : ∀ i, MemLp (coordinateDeriv u i) 2 (volume.restrict (Ω : Set (Point d)))) :
    value Ω (spatialCutoffSmoothTrial hf hL hu h₀ h₁) =
      (spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))
        (value Ω (ofSmooth hu h₀ h₁)) := by
  apply Lp.ext
  filter_upwards [(spatialCutoffProduct_memLp hf h₀).coeFn_toLp,
    (spatialCutoffValueSymbol hf).operator_coeFn
      (volume.restrict (Ω : Set (Point d))) (value Ω (ofSmooth hu h₀ h₁)),
    h₀.coeFn_toLp] with x ha hb hc
  change (spatialCutoffProduct_memLp hf h₀).toLp _ x = _ at ha ⊢
  rw [ha, hb]
  change (f x : ℂ) * u x = (f x : ℂ) * h₀.toLp u x
  rw [hc]

theorem spatialCutoffSmoothTrial_gradient (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) {u : Point d → ℂ} (hu : ContDiff ℝ 1 u)
    (h₀ : MemLp u 2 (volume.restrict (Ω : Set (Point d))))
    (h₁ : ∀ i, MemLp (coordinateDeriv u i) 2 (volume.restrict (Ω : Set (Point d))))
    (i : Fin d) :
    gradient Ω (spatialCutoffSmoothTrial hf hL hu h₀ h₁) i =
      (spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))
        (gradient Ω (ofSmooth hu h₀ h₁) i) +
      (spatialCutoffDerivativeSymbol hf hL i).operator
        (volume.restrict (Ω : Set (Point d))) (value Ω (ofSmooth hu h₀ h₁)) := by
  let A := (spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))
    (gradient Ω (ofSmooth hu h₀ h₁) i)
  let B := (spatialCutoffDerivativeSymbol hf hL i).operator
    (volume.restrict (Ω : Set (Point d))) (value Ω (ofSmooth hu h₀ h₁))
  apply Lp.ext
  filter_upwards [(spatialCutoffProduct_derivative_memLp hf hL hu h₀ h₁ i).coeFn_toLp,
    (spatialCutoffValueSymbol hf).operator_coeFn
      (volume.restrict (Ω : Set (Point d))) (gradient Ω (ofSmooth hu h₀ h₁) i),
    (spatialCutoffDerivativeSymbol hf hL i).operator_coeFn
      (volume.restrict (Ω : Set (Point d))) (value Ω (ofSmooth hu h₀ h₁)),
    (h₁ i).coeFn_toLp, h₀.coeFn_toLp, Lp.coeFn_add A B] with x ha hb hc hd he hab
  change (spatialCutoffProduct_derivative_memLp hf hL hu h₀ h₁ i).toLp _ x = _ at ha ⊢
  rw [ha, hab, Pi.add_apply]
  change _ = A x + B x
  change A x = _ at hb
  change B x = _ at hc
  rw [hb, hc]
  change coordinateDeriv (spatialCutoffProduct f u) i x =
    (f x : ℂ) * (h₁ i).toLp _ x + (_root_.gradient f x i : ℂ) * h₀.toLp u x
  rw [hd, he, coordinateDeriv_spatialCutoffProduct (hf.smooth.of_le (by simp)) hu]

end HighDimensionalNeumannPolya
