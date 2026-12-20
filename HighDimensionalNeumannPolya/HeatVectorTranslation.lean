module

public import HighDimensionalNeumannPolya.GaussianHeatLoss
public import HighDimensionalNeumannPolya.SpatialDensityEndpointBounds
public import HighDimensionalNeumannPolya.ConditionalAverages

/-! A common Gaussian translation for an entire vector of spatial
coefficients. This loses no dimension factor. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter ProbabilityTheory
open scoped Topology
variable {ι : Type} [Fintype ι] {S : Opens (Point d)} {s : ℝ≥0}
  {q : ι → BoundedSymbol (Point d)} {M : ℝ}

def translatedPair (f : FreeL2 d) (y : Point d) : ℝ := (⟪spatialTranslation y f,f⟫_ℂ).re

theorem translatedPair_mean (f : FreeL2 d) (hf : Integrable (f : Point d → ℂ)) (s : ℝ≥0) :
    Averages (stdGaussian (Point d)) (fun z => translatedPair f (heatDisplacement s z))
      (heatPairing s f) := by
  let g := fun z => ‖spatialTranslation (heatDisplacement s z) f - f‖ ^ 2
  have hi : Integrable g (stdGaussian (Point d)) := by
    unfold g
    simp_rw [norm_spatialTranslation_sub_sq _ f hf]
    exact (integrable_gaussian_translationKernel s f).integral_prod_left
  have he (z : Point d) : translatedPair f (heatDisplacement s z) = ‖f‖ ^ 2 - (1/2:ℝ) * g z := by
    unfold translatedPair g
    rw [norm_sub_sq (𝕜:=ℂ),norm_spatialTranslation]
    change _ = ‖f‖^2 - (1/2:ℝ) * (‖f‖^2 - 2 * (⟪_,_⟫_ℂ).re + ‖f‖^2)
    ring
  simp_rw [he]
  refine ⟨(integrable_const _).sub (hi.const_mul _),?_⟩
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,show ∫ z, g z ∂stdGaussian (Point d) =
      2 * (‖f‖^2 - heatPairing s f) from integral_gaussian_translationDifference s f hf]
  ring

theorem translatedPair_eq (f : FreeL2 d) {a : Point d → ℂ} (ha : f =ᵐ[volume] a)
    (y : Point d) :
    Averages volume (fun x => (⟪a (x+y),a x⟫_ℂ).re) (translatedPair f y) := by
  have h : Averages volume (fun x => (⟪spatialTranslation y f x, f x⟫_ℂ).re)
      (translatedPair f y) := by
    have hi := L2.integrable_inner (𝕜:=ℂ) (spatialTranslation y f) f
    refine ⟨hi.re,?_⟩
    rw [translatedPair,L2.inner_def]
    exact integral_re hi
  apply h.congr
  filter_upwards [spatialTranslation_coeFn y f,ha,
    (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp ha] with x h₁ h₂ h₃
  change f (x+y) = a (x+y) at h₃
  rw [h₁,h₂,h₃]

theorem vector_pair_le {a b : ι → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∑ i, ‖a i‖^2 ≤ A^2) (hb : ∑ i, ‖b i‖^2 ≤ B^2) :
    ∑ i, (⟪a i,b i⟫_ℂ).re ≤ A * B := by
  apply le_trans (Finset.sum_le_sum (fun i _ => re_inner_le_norm (𝕜:=ℂ) (a i) (b i)))
  apply le_of_sq_le_sq _ (mul_nonneg hA hB)
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖a i‖) (fun i => ‖b i‖)).trans
    (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem Averages.sum_all {P : Type} [MeasurableSpace P] {μ : Measure P}
    {F : ι → P → ℝ} {c : ι → ℝ} (h : ∀ i, Averages μ (F i) (c i)) :
    Averages μ (fun p => ∑ i, F i p) (∑ i, c i) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).integrable),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).integrable)]
  exact Finset.sum_congr rfl fun i _ => (h i).integral

theorem Averages.le_of_le {P : Type} [MeasurableSpace P] {μ : Measure P}
    {F G : P → ℝ} {c e : ℝ} (h : Averages μ F c) (k : Averages μ G e)
    (hb : ∀ p, F p ≤ G p) : c ≤ e := by
  rw [← h.integral,← k.integral]
  exact integral_mono h.integrable k.integrable hb

end HighDimensionalNeumannPolya
