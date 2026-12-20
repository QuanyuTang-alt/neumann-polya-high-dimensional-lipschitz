module

public import HighDimensionalNeumannPolya.GaussianFrozenErrorWeight
public import HighDimensionalNeumannPolya.PhysicalSymbolDerivatives
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Dimension-independent exponential tails for the actual regularization.
The estimate keeps the manuscript's weight exp(t + g), and proves
integrability of the marked function before estimating its integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem physicalRegularization_mul (k ε : ℝ≥0) (y : Point d) :
    physicalRegularization (k * ε) y = (k : ℝ) * physicalRegularization ε y := by
  simp only [physicalRegularization, regularization, NNReal.coe_mul]
  ring

theorem integrable_relativeGaussian_exp_double_regularization (ε : ℝ≥0) :
    Integrable (fun y : Point d => Real.exp (2 * physicalRegularization ε y))
      (relativeGaussian d) := by
  have h := integrable_relativeGaussian_exp_regularization (d := d) (2 * ε)
  change Integrable (fun y => Real.exp (physicalRegularization (2 * ε) y))
    (relativeGaussian d) at h
  simpa only [physicalRegularization_mul, NNReal.coe_ofNat] using h

theorem integral_relativeGaussian_exp_double_regularization_le (ε : ℝ≥0) :
    (∫ y : Point d, Real.exp (2 * physicalRegularization ε y) ∂relativeGaussian d) ≤
      gaussianRegularizationExponentialConstant (2 * ε) := by
  have h := integral_relativeGaussian_exp_regularization_le (d := d) (2 * ε)
  change (∫ y, Real.exp (physicalRegularization (2 * ε) y) ∂relativeGaussian d) ≤ _ at h
  simpa only [physicalRegularization_mul, NNReal.coe_ofNat] using h

def gaussianHighRegularizationRegion (ε : ℝ≥0) (G : ℝ) : Set (Point d) :=
  {y | G < physicalRegularization ε y}

theorem measurableSet_gaussianHighRegularizationRegion (ε : ℝ≥0) (G : ℝ) :
    MeasurableSet (gaussianHighRegularizationRegion (d := d) ε G) :=
  measurableSet_lt measurable_const
    (contDiff_physicalRegularization ε (n := 1)).continuous.measurable

theorem gaussianHighRegularization_weighted_integral_le (ε : ℝ≥0)
    {t T G C B : ℝ} (htT : t ≤ T) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {F : Point d → ℂ} (hF : AEStronglyMeasurable F (relativeGaussian d))
    (hbound : ∀ y, ‖F y‖ ≤ C * B) :
    let tail := (gaussianHighRegularizationRegion ε G).indicator
      (fun y => (Real.exp (t + physicalRegularization ε y) : ℂ) * F y)
    Integrable tail (relativeGaussian d) ∧
      (∫ y, ‖tail y‖ ∂relativeGaussian d) ≤
        (C * Real.exp (T - G) * gaussianRegularizationExponentialConstant (2 * ε)) * B ∧
      ‖∫ y, tail y ∂relativeGaussian d‖ ≤
        (C * Real.exp (T - G) * gaussianRegularizationExponentialConstant (2 * ε)) * B := by
  let tail := (gaussianHighRegularizationRegion ε G).indicator
    (fun y => (Real.exp (t + physicalRegularization ε y) : ℂ) * F y)
  let K := C * B * Real.exp (T - G)
  have he : Continuous (fun y : Point d =>
      (Real.exp (t + physicalRegularization ε y) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.add (contDiff_physicalRegularization ε (n := 1)).continuous))
  have hm : AEStronglyMeasurable tail (relativeGaussian d) :=
    (he.aestronglyMeasurable.mul hF).indicator
      (measurableSet_gaussianHighRegularizationRegion ε G)
  have hiD : Integrable (fun y : Point d => K * Real.exp (2 * physicalRegularization ε y))
      (relativeGaussian d) :=
    (integrable_relativeGaussian_exp_double_regularization ε).const_mul K
  have hp (y : Point d) : ‖tail y‖ ≤ K * Real.exp (2 * physicalRegularization ε y) := by
    by_cases hy : y ∈ gaussianHighRegularizationRegion ε G
    · have hg : G < physicalRegularization ε y := hy
      change ‖(gaussianHighRegularizationRegion ε G).indicator _ y‖ ≤ _
      rw [indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hw : Real.exp (t + physicalRegularization ε y) ≤
          Real.exp (T - G) * Real.exp (2 * physicalRegularization ε y) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [htT, hg])
      calc
        _ ≤ (Real.exp (T - G) * Real.exp (2 * physicalRegularization ε y)) * (C * B) :=
          mul_le_mul hw (hbound y) (norm_nonneg _) (by positivity)
        _ = _ := by dsimp only [K]; ring
    · change ‖(gaussianHighRegularizationRegion ε G).indicator _ y‖ ≤ _
      rw [indicator_of_notMem hy, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hC hB) (Real.exp_pos _).le)
        (Real.exp_pos _).le
  have hi := hiD.mono' hm (Filter.Eventually.of_forall hp)
  have hn : (∫ y, ‖tail y‖ ∂relativeGaussian d) ≤
      (C * Real.exp (T - G) * gaussianRegularizationExponentialConstant (2 * ε)) * B := by
    calc
      _ ≤ ∫ y, K * Real.exp (2 * physicalRegularization ε y) ∂relativeGaussian d :=
        integral_mono hi.norm hiD hp
      _ = K * ∫ y, Real.exp (2 * physicalRegularization ε y) ∂relativeGaussian d :=
        integral_const_mul _ _
      _ ≤ K * gaussianRegularizationExponentialConstant (2 * ε) :=
        mul_le_mul_of_nonneg_left (integral_relativeGaussian_exp_double_regularization_le ε)
          (mul_nonneg (mul_nonneg hC hB) (Real.exp_pos _).le)
      _ = _ := by dsimp only [K]; ring
  exact ⟨hi, hn, (norm_integral_le_integral_norm _).trans hn⟩

theorem exists_gaussianHighRegularization_tail_accuracy (ε : ℝ≥0) (T C : ℝ)
    (hC : 0 ≤ C) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, ∀ B : ℝ, 0 ≤ B → ∀ t : ℝ, t ≤ T →
        ∀ F : Point d → ℂ, AEStronglyMeasurable F (relativeGaussian d) →
          (∀ y, ‖F y‖ ≤ C * B) →
            let tail := (gaussianHighRegularizationRegion ε G).indicator
              (fun y => (Real.exp (t + physicalRegularization ε y) : ℂ) * F y)
            Integrable tail (relativeGaussian d) ∧
              (∫ y, ‖tail y‖ ∂relativeGaussian d) ≤ η * B ∧
              ‖∫ y, tail y ∂relativeGaussian d‖ ≤ η * B := by
  let K := C * Real.exp T * gaussianRegularizationExponentialConstant (2 * ε)
  have ht : Filter.Tendsto (fun G : ℝ => Real.exp (-G) * K) Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const K
  have hev : ∀ᶠ G : ℝ in Filter.atTop, Real.exp (-G) * K < η :=
    ht.eventually (gt_mem_nhds hη)
  obtain ⟨G₁, hG₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max G₁ 0, le_max_right _ _, ?_⟩
  intro G hG d B hB t htT F hF hb
  have hK : C * Real.exp (T - G) * gaussianRegularizationExponentialConstant (2 * ε) ≤ η := by
    have h := (hG₁ G ((le_max_left G₁ 0).trans hG)).le
    rw [sub_eq_add_neg, Real.exp_add]
    convert h using 1
    dsimp only [K]
    ring
  have hh := gaussianHighRegularization_weighted_integral_le ε (G := G) htT hC hB hF hb
  exact ⟨hh.1, hh.2.1.trans (mul_le_mul_of_nonneg_right hK hB),
    hh.2.2.trans (mul_le_mul_of_nonneg_right hK hB)⟩

end HighDimensionalNeumannPolya
