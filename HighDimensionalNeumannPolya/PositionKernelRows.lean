module

public import HighDimensionalNeumannPolya.FourierKernel
public import HighDimensionalNeumannPolya.IndicatorTranslation
public import HighDimensionalNeumannPolya.IntegralKernelHilbertSchmidt

/-!
The Fourier position projection has genuine Hilbert-space rows for
every whole-space L² input. No L¹ condition is imposed on the input.
The rows are Fourier transforms of modulated finite-volume indicators.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

theorem domainIndicator_eq_positionIndicator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    domainIndicator Ω hfinite =ᵐ[volume] positionIndicator Ω := by
  refine (domainIndicator_coeFn Ω hfinite).trans ?_
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ (Ω : Set (Point d)) <;> simp [realIndicator, positionIndicator, hx]

theorem integrable_positionMultiplier (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (f : FreeL2 d) :
    Integrable (positionMultiplier Ω f : Point d → ℂ) := by
  have hi := (Lp.memLp (domainIndicator Ω hfinite)).integrable_mul (Lp.memLp f)
  refine hi.congr ?_
  filter_upwards [domainIndicator_eq_positionIndicator Ω hfinite,
    positionMultiplier_coeFn Ω f] with x hi hm
  change domainIndicator Ω hfinite x * f x = positionMultiplier Ω f x
  rw [hi, hm]
  by_cases hx : x ∈ (Ω : Set (Point d)) <;> simp [positionIndicator, hx]

def positionRowSpatial (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) : FreeL2 d :=
  (translationPhaseSymbol ξ).operator volume (domainIndicator Ω hfinite)

def positionRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) : FreeL2 d :=
  𝓕 (positionRowSpatial Ω hfinite ξ)

theorem positionRowSpatial_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) :
    positionRowSpatial Ω hfinite ξ =ᵐ[volume]
      fun y => translationPhase ξ y * positionIndicator Ω y := by
  filter_upwards [(translationPhaseSymbol ξ).operator_coeFn volume (domainIndicator Ω hfinite),
    domainIndicator_eq_positionIndicator Ω hfinite] with y hm hi
  change (translationPhaseSymbol ξ).operator volume (domainIndicator Ω hfinite) y = _
  rw [hm, hi]
  rfl

theorem integrable_positionRowSpatial (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) :
    Integrable (positionRowSpatial Ω hfinite ξ : Point d → ℂ) := by
  have hi := (integrable_positionIndicator Ω hfinite).bdd_mul
    ((continuous_translationPhase.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => (norm_translationPhase ξ y).le)
  exact hi.congr (positionRowSpatial_coeFn Ω hfinite ξ).symm

theorem conj_translationPhase (ξ y : Point d) :
    (starRingEnd ℂ) (translationPhase ξ y) = forwardPhase y ξ := by
  unfold translationPhase forwardPhase
  rw [Circle.starRingEnd_addChar, real_inner_comm]

theorem conj_positionIndicator (Ω : Opens (Point d)) (y : Point d) :
    (starRingEnd ℂ) (positionIndicator Ω y) = positionIndicator Ω y := by
  by_cases hy : y ∈ (Ω : Set (Point d)) <;> simp [positionIndicator, hy]

theorem inner_positionRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) (f : FreeL2 d) :
    ⟪positionRow Ω hfinite ξ, f⟫_ℂ =
      𝓕 (positionMultiplier Ω (𝓕⁻ f) : Point d → ℂ) ξ := by
  have hu : ⟪positionRow Ω hfinite ξ, f⟫_ℂ =
      ⟪positionRowSpatial Ω hfinite ξ, 𝓕⁻ f⟫_ℂ := by
    calc
      _ = ⟪𝓕 (positionRowSpatial Ω hfinite ξ), 𝓕 (𝓕⁻ f : FreeL2 d)⟫_ℂ := by
        rw [fourier_fourierInv_eq]
        rfl
      _ = _ := Lp.inner_fourier_eq _ _
  rw [hu, L2.inner_def, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards [positionRowSpatial_coeFn Ω hfinite ξ,
    positionMultiplier_coeFn Ω (𝓕⁻ f)] with y hr hm
  rw [hr]
  simp only [RCLike.inner_apply, map_mul, conj_translationPhase, conj_positionIndicator]
  rw [hm]
  change (𝓕⁻ f) y * (forwardPhase y ξ * positionIndicator Ω y) =
    forwardPhase y ξ * (Ω : Set (Point d)).indicator (fun y => (𝓕⁻ f : FreeL2 d) y) y
  by_cases hy : y ∈ (Ω : Set (Point d)) <;> simp [positionIndicator, hy, mul_comm]

theorem positionProjection_rows (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (f : FreeL2 d) :
    positionProjection Ω f =ᵐ[volume] fun ξ => ⟪positionRow Ω hfinite ξ, f⟫_ℂ := by
  rw [positionProjection_apply]
  exact (fourierL2_ae_eq_integral _ (integrable_positionMultiplier Ω hfinite (𝓕⁻ f))).trans
    (Filter.Eventually.of_forall fun ξ => (inner_positionRow Ω hfinite ξ f).symm)

theorem forwardPhase_mul_translationPhase (y η ξ : Point d) :
    forwardPhase y η * translationPhase ξ y = forwardPhase y (η - ξ) := by
  rw [mul_comm]
  have he : translationPhase ξ y =
      ((Real.fourierChar ⟪y, ξ⟫_ℝ : Circle) : ℂ) := by
    unfold translationPhase
    rw [real_inner_comm]
  rw [he]
  exact inversePhase_mul_forwardPhase y η ξ

theorem fourier_translationPhase_mul (Ω : Opens (Point d)) (ξ η : Point d) :
    𝓕 (fun y => translationPhase ξ y * positionIndicator Ω y) η =
      𝓕 (positionIndicator Ω) (η - ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change forwardPhase y η * (translationPhase ξ y * positionIndicator Ω y) =
      forwardPhase y (η - ξ) * positionIndicator Ω y
    rw [← mul_assoc, forwardPhase_mul_translationPhase]

theorem positionRow_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) :
    positionRow Ω hfinite ξ =ᵐ[volume] fun η => positionKernel Ω η ξ := by
  refine (fourierL2_ae_eq_integral _ (integrable_positionRowSpatial Ω hfinite ξ)).trans ?_
  exact Filter.Eventually.of_forall fun η => by
    rw [Real.fourier_congr_ae (positionRowSpatial_coeFn Ω hfinite ξ) η,
      fourier_translationPhase_mul]
    rfl

theorem conj_positionKernel (Ω : Opens (Point d)) (ξ η : Point d) :
    (starRingEnd ℂ) (positionKernel Ω ξ η) = positionKernel Ω η ξ := by
  rw [positionKernel, positionKernel, Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change (starRingEnd ℂ) (forwardPhase y (ξ - η) * positionIndicator Ω y) =
      forwardPhase y (η - ξ) * positionIndicator Ω y
    rw [map_mul, conj_positionIndicator]
    congr 1
    unfold forwardPhase
    rw [Circle.starRingEnd_addChar]
    congr 2
    rw [inner_sub_right, inner_sub_right]
    ring

theorem positionRow_conj_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) :
    positionRow Ω hfinite ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (positionKernel Ω ξ η) := by
  simpa only [conj_positionKernel] using positionRow_coeFn Ω hfinite ξ

theorem positionKernelRow_memLp (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) :
    MemLp (fun η => (starRingEnd ℂ) (positionKernel Ω ξ η)) 2 volume :=
  MemLp.ae_eq (positionRow_conj_kernel Ω hfinite ξ) (Lp.memLp (positionRow Ω hfinite ξ))

theorem inner_positionRow_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) (f : FreeL2 d) :
    ⟪positionRow Ω hfinite ξ, f⟫_ℂ =
      ∫ η, positionKernel Ω ξ η * f η := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [positionRow_conj_kernel Ω hfinite ξ] with η hη
  rw [hη]
  simp only [RCLike.inner_apply, starRingEnd_self_apply]
  exact mul_comm _ _

theorem positionProjection_kernel_full (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (f : FreeL2 d) :
    positionProjection Ω f =ᵐ[volume]
      fun ξ => ∫ η, positionKernel Ω ξ η * f η := by
  simpa only [inner_positionRow_kernel] using positionProjection_rows Ω hfinite f

end HighDimensionalNeumannPolya.ComplexNeumann
