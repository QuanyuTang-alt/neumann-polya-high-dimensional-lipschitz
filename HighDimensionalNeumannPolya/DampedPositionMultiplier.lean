module

public import HighDimensionalNeumannPolya.HeatPositionSymbol
public import HighDimensionalNeumannPolya.PositionKernelRows
public import HighDimensionalNeumannPolya.DampedSupportedKernel

/-!
The heat-damped position operator is the Fourier conjugate of actual
multiplication by (chi - exp(tau Delta) chi)/tau. Its operator norm is
at most 2/tau and its momentum kernel is the literal q_tau P kernel.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def dampedPositionFunction (Ω : Opens (Point d)) (τ : ℝ≥0) (x : Point d) : ℂ :=
  ((τ : ℝ)⁻¹ : ℂ) * (positionIndicator Ω x - heatPositionIndicator Ω τ x)

theorem measurable_dampedPositionFunction (Ω : Opens (Point d)) (τ : ℝ≥0) :
    Measurable (dampedPositionFunction Ω τ) :=
  measurable_const.mul ((measurable_positionIndicator Ω).sub (measurable_heatPositionIndicator Ω τ))

theorem integrable_dampedPositionFunction (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (τ : ℝ≥0) :
    Integrable (dampedPositionFunction Ω τ) :=
  ((integrable_positionIndicator Ω hfinite).sub
    (integrable_heatPositionIndicator Ω hfinite τ)).const_mul _

theorem norm_dampedPositionFunction_le (Ω : Opens (Point d)) {τ : ℝ≥0}
    (hτ : 0 < τ) (x : Point d) :
    ‖dampedPositionFunction Ω τ x‖ ≤ 2 / (τ : ℝ) := by
  have hτR : (0 : ℝ) < τ := hτ
  have hnum : ‖positionIndicator Ω x - heatPositionIndicator Ω τ x‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      linarith only [norm_positionIndicator_le_one Ω x, norm_heatPositionIndicator_le_one Ω τ x])
  rw [dampedPositionFunction, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hτR]
  exact (mul_le_mul_of_nonneg_left hnum (inv_pos.mpr hτR).le).trans_eq (by ring)

def dampedPositionSymbol (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ) :
    BoundedSymbol (Point d) where
  symbol := dampedPositionFunction Ω τ
  measurable := measurable_dampedPositionFunction Ω τ
  bound := ⟨2 / (τ : ℝ), by positivity⟩
  norm_le x := norm_dampedPositionFunction_le Ω hτ x

theorem conj_heatPositionIndicator (Ω : Opens (Point d)) (τ : ℝ≥0) (x : Point d) :
    (starRingEnd ℂ) (heatPositionIndicator Ω τ x) = heatPositionIndicator Ω τ x := by
  rw [heatPositionIndicator, ← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => conj_positionIndicator Ω _

theorem conj_dampedPositionFunction (Ω : Opens (Point d)) (τ : ℝ≥0) (x : Point d) :
    (starRingEnd ℂ) (dampedPositionFunction Ω τ x) = dampedPositionFunction Ω τ x := by
  simp only [dampedPositionFunction, map_mul, map_sub, map_inv₀, Complex.conj_ofReal,
    conj_positionIndicator, conj_heatPositionIndicator]

theorem heatSymbol_eq_exp_momentum (τ : ℝ≥0) (ξ : Point d) :
    heatSymbol τ ξ = Real.exp (-(τ : ℝ) * momentumLength ξ ^ 2) := by
  rw [heatSymbol, momentumLength]
  congr 1
  ring

theorem fourier_dampedPositionFunction (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (τ : ℝ≥0) (ξ : Point d) :
    𝓕 (dampedPositionFunction Ω τ) ξ =
      (dampedDisplacement τ (momentumLength ξ ^ 2) : ℂ) * 𝓕 (positionIndicator Ω) ξ := by
  have he : 𝓕 (dampedPositionFunction Ω τ) ξ = ((τ : ℝ)⁻¹ : ℂ) *
      (𝓕 (positionIndicator Ω) ξ - 𝓕 (heatPositionIndicator Ω τ) ξ) := by
    change (∫ x, forwardPhase x ξ * dampedPositionFunction Ω τ x) = _
    calc
      _ = ∫ x, ((τ : ℝ)⁻¹ : ℂ) *
          (forwardPhase x ξ * positionIndicator Ω x -
            forwardPhase x ξ * heatPositionIndicator Ω τ x) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change forwardPhase x ξ * dampedPositionFunction Ω τ x = _
          rw [dampedPositionFunction]
          ring
      _ = _ := by
        rw [integral_const_mul,
          integral_sub (integrable_forwardModulation (integrable_positionIndicator Ω hfinite) ξ)
            (integrable_forwardModulation (integrable_heatPositionIndicator Ω hfinite τ) ξ)]
        rfl
  rw [he, fourier_heatPositionIndicator Ω hfinite τ ξ, heatSymbol_eq_exp_momentum,
    dampedDisplacement]
  push_cast
  ring

def fourierConjugateSymbol (m : BoundedSymbol (Point d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  (fourierCLM ℂ (FreeL2 d)).comp ((m.operator volume).comp (fourierInvCLM ℂ (FreeL2 d)))

theorem fourierConjugateSymbol_apply (m : BoundedSymbol (Point d)) (f : FreeL2 d) :
    fourierConjugateSymbol m f = 𝓕 (m.operator volume (𝓕⁻ f)) := rfl

theorem norm_fourierConjugateSymbol_le (m : BoundedSymbol (Point d)) :
    ‖fourierConjugateSymbol m‖ ≤ m.bound := by
  apply ContinuousLinearMap.opNorm_le_bound _ m.bound.coe_nonneg
  intro f
  rw [fourierConjugateSymbol_apply, Lp.norm_fourier_eq]
  exact (m.norm_applyL2_le volume (𝓕⁻ f)).trans_eq (by
    rw [← Lp.norm_fourier_eq (𝓕⁻ f), fourier_fourierInv_eq])

theorem integrable_symbol_inverseFourier (m : BoundedSymbol (Point d))
    (hi : Integrable m.symbol) (f : FreeL2 d) (hf : Integrable (f : Point d → ℂ)) :
    Integrable (m.operator volume (𝓕⁻ f) : Point d → ℂ) := by
  have hprod : Integrable (fun x => m.symbol x * 𝓕⁻ (f : Point d → ℂ) x) :=
    hi.mul_bdd (continuous_inverseFourierIntegral hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.fourierInv_eq_fourier_neg]
        exact Real.norm_fourier_le_integral_norm _ _)
  apply hprod.congr
  filter_upwards [m.operator_coeFn volume (𝓕⁻ f), inverseFourierL2_ae_eq_integral f hf] with x hm hF
  rw [hm, hF]

theorem fourierConjugateSymbol_kernel (m : BoundedSymbol (Point d))
    (hi : Integrable m.symbol) (f : FreeL2 d) (hf : Integrable (f : Point d → ℂ)) :
    fourierConjugateSymbol m f =ᵐ[volume]
      fun ξ => ∫ η, 𝓕 m.symbol (ξ - η) * f η := by
  rw [fourierConjugateSymbol_apply]
  refine (fourierL2_ae_eq_integral _ (integrable_symbol_inverseFourier m hi f hf)).trans ?_
  exact Filter.Eventually.of_forall fun ξ => by
    calc
      _ = 𝓕 (fun x => m.symbol x * 𝓕⁻ (f : Point d → ℂ) x) ξ := by
        apply Real.fourier_congr_ae
        filter_upwards [m.operator_coeFn volume (𝓕⁻ f), inverseFourierL2_ae_eq_integral f hf]
          with x hm hF
        rw [hm, hF]
      _ = _ := fourier_mul_inverseFourier hi hf ξ

def dampedPositionOperator (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  fourierConjugateSymbol (dampedPositionSymbol Ω τ hτ)

theorem norm_dampedPositionOperator_le (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ) :
    ‖dampedPositionOperator Ω τ hτ‖ ≤ 2 / (τ : ℝ) :=
  norm_fourierConjugateSymbol_le _

theorem dampedPositionOperator_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (f : FreeL2 d) (hf : Integrable (f : Point d → ℂ)) :
    dampedPositionOperator Ω τ hτ f =ᵐ[volume] fun ξ =>
      ∫ η, (dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) *
        positionKernel Ω ξ η * f η := by
  have h := fourierConjugateSymbol_kernel (dampedPositionSymbol Ω τ hτ)
    (integrable_dampedPositionFunction Ω hfinite τ) f hf
  refine h.trans (Filter.Eventually.of_forall fun ξ => ?_)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun η => by
    change 𝓕 (dampedPositionSymbol Ω τ hτ).symbol (ξ - η) * f η =
      (dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) * positionKernel Ω ξ η * f η
    rw [show (dampedPositionSymbol Ω τ hτ).symbol = dampedPositionFunction Ω τ from rfl,
      fourier_dampedPositionFunction Ω hfinite τ]
    rfl

theorem dampedPositionOperator_selfAdjoint (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ) :
    IsSelfAdjoint (dampedPositionOperator Ω τ hτ) := by
  have hs := (dampedPositionSymbol Ω τ hτ).operator_selfAdjoint volume
    (conj_dampedPositionFunction Ω τ)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪𝓕 ((dampedPositionSymbol Ω τ hτ).operator volume (𝓕⁻ f)), g⟫_ℂ =
    ⟪f, 𝓕 ((dampedPositionSymbol Ω τ hτ).operator volume (𝓕⁻ g))⟫_ℂ
  calc
    _ = ⟪(dampedPositionSymbol Ω τ hτ).operator volume (𝓕⁻ f), 𝓕⁻ g⟫_ℂ := by
      rw [← Lp.inner_fourier_eq
        ((dampedPositionSymbol Ω τ hτ).operator volume (𝓕⁻ f)) (𝓕⁻ g),
        fourier_fourierInv_eq]
    _ = ⟪𝓕⁻ f, (dampedPositionSymbol Ω τ hτ).operator volume (𝓕⁻ g)⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs) _ _
    _ = _ := by
      rw [← Lp.inner_fourier_eq (𝓕⁻ f)
        ((dampedPositionSymbol Ω τ hτ).operator volume (𝓕⁻ g)), fourier_fourierInv_eq]

end HighDimensionalNeumannPolya
