module

public import HighDimensionalNeumannPolya.DampedPositionMultiplier
public import HighDimensionalNeumannPolya.KernelRowOperations

/-!
Fourier conjugates of real bounded L¹ ∩ L² symbols have actual Hilbert
rows on all of L². In particular the heat-damped position operator
has its literal displacement kernel without an L¹ input assumption.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def symbolRowSpatial (m : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume) (ξ : Point d) : FreeL2 d :=
  (translationPhaseSymbol ξ).operator volume (hm.toLp m.symbol)

def symbolRow (m : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume) (ξ : Point d) : FreeL2 d :=
  𝓕 (symbolRowSpatial m hm ξ)

theorem symbolRowSpatial_coeFn (m : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume) (ξ : Point d) :
    symbolRowSpatial m hm ξ =ᵐ[volume] fun y => translationPhase ξ y * m.symbol y := by
  filter_upwards [(translationPhaseSymbol ξ).operator_coeFn volume (hm.toLp m.symbol),
    hm.coeFn_toLp] with y ht hv
  change (translationPhaseSymbol ξ).operator volume (hm.toLp _) y = _
  rw [ht, hv]
  rfl

theorem integrable_symbolRowSpatial (m : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume) (hi : Integrable m.symbol) (ξ : Point d) :
    Integrable (symbolRowSpatial m hm ξ : Point d → ℂ) := by
  have h := hi.bdd_mul
    ((continuous_translationPhase.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => (norm_translationPhase ξ y).le)
  exact h.congr (symbolRowSpatial_coeFn m hm ξ).symm

theorem integrable_L2Symbol_product (m : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume) (f : FreeL2 d) :
    Integrable (m.operator volume f : Point d → ℂ) :=
  (hm.integrable_mul (Lp.memLp f)).congr (m.operator_coeFn volume f).symm

theorem inner_symbolRow (m : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume)
    (hr : ∀ y, (starRingEnd ℂ) (m.symbol y) = m.symbol y)
    (ξ : Point d) (f : FreeL2 d) :
    ⟪symbolRow m hm ξ, f⟫_ℂ =
      𝓕 (m.operator volume (𝓕⁻ f) : Point d → ℂ) ξ := by
  have hu : ⟪symbolRow m hm ξ, f⟫_ℂ =
      ⟪symbolRowSpatial m hm ξ, 𝓕⁻ f⟫_ℂ := by
    calc
      _ = ⟪𝓕 (symbolRowSpatial m hm ξ), 𝓕 (𝓕⁻ f : FreeL2 d)⟫_ℂ := by
        rw [fourier_fourierInv_eq]
        rfl
      _ = _ := Lp.inner_fourier_eq _ _
  rw [hu, L2.inner_def, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards [symbolRowSpatial_coeFn m hm ξ, m.operator_coeFn volume (𝓕⁻ f)]
    with y hs ho
  rw [hs]
  simp only [RCLike.inner_apply, map_mul, conj_translationPhase, hr]
  rw [ho]
  change (𝓕⁻ f) y * (forwardPhase y ξ * m.symbol y) =
    forwardPhase y ξ * (m.symbol y * (𝓕⁻ f) y)
  ring

theorem fourierConjugateSymbol_rows (m : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume)
    (hr : ∀ y, (starRingEnd ℂ) (m.symbol y) = m.symbol y) (f : FreeL2 d) :
    fourierConjugateSymbol m f =ᵐ[volume] fun ξ => ⟪symbolRow m hm ξ, f⟫_ℂ := by
  rw [fourierConjugateSymbol_apply]
  exact (fourierL2_ae_eq_integral _ (integrable_L2Symbol_product m hm (𝓕⁻ f))).trans
    (Filter.Eventually.of_forall fun ξ => (inner_symbolRow m hm hr ξ f).symm)

theorem fourier_translationPhase_symbol (m : BoundedSymbol (Point d)) (ξ η : Point d) :
    𝓕 (fun y => translationPhase ξ y * m.symbol y) η = 𝓕 m.symbol (η - ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change forwardPhase y η * (translationPhase ξ y * m.symbol y) =
      forwardPhase y (η - ξ) * m.symbol y
    rw [← mul_assoc, forwardPhase_mul_translationPhase]

theorem conj_fourier_realSymbol (m : BoundedSymbol (Point d))
    (hr : ∀ y, (starRingEnd ℂ) (m.symbol y) = m.symbol y) (ξ η : Point d) :
    (starRingEnd ℂ) (𝓕 m.symbol (ξ - η)) = 𝓕 m.symbol (η - ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change (starRingEnd ℂ) (forwardPhase y (ξ - η) * m.symbol y) =
      forwardPhase y (η - ξ) * m.symbol y
    rw [map_mul, hr]
    congr 1
    unfold forwardPhase
    rw [Circle.starRingEnd_addChar]
    congr 2
    rw [inner_sub_right, inner_sub_right]
    ring

theorem symbolRow_conj_kernel (m : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume) (hi : Integrable m.symbol)
    (hr : ∀ y, (starRingEnd ℂ) (m.symbol y) = m.symbol y) (ξ : Point d) :
    symbolRow m hm ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (𝓕 m.symbol (ξ - η)) := by
  refine (fourierL2_ae_eq_integral _ (integrable_symbolRowSpatial m hm hi ξ)).trans ?_
  exact Filter.Eventually.of_forall fun η => by
    dsimp only
    rw [Real.fourier_congr_ae (symbolRowSpatial_coeFn m hm ξ) η,
      fourier_translationPhase_symbol, conj_fourier_realSymbol m hr ξ η]

theorem fourierConjugateSymbol_kernel_full (m : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume) (hi : Integrable m.symbol)
    (hr : ∀ y, (starRingEnd ℂ) (m.symbol y) = m.symbol y) (f : FreeL2 d) :
    fourierConjugateSymbol m f =ᵐ[volume] fun ξ => ∫ η, 𝓕 m.symbol (ξ - η) * f η :=
  rows_integralKernel _ (symbolRow m hm) _
    (fourierConjugateSymbol_rows m hm hr) (symbolRow_conj_kernel m hm hi hr) f

theorem memLp_dampedPositionFunction (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (τ : ℝ≥0) :
    MemLp (dampedPositionFunction Ω τ) 2 volume := by
  have hχ : MemLp (positionIndicator Ω) 2 volume :=
    MemLp.ae_eq (domainIndicator_eq_positionIndicator Ω hfinite)
      (Lp.memLp (domainIndicator Ω hfinite))
  exact (hχ.sub (memLp_heatPositionIndicator Ω hfinite τ)).const_mul _

def dampedPositionRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (τ : ℝ≥0) (hτ : 0 < τ)
    (ξ : Point d) : FreeL2 d :=
  symbolRow (dampedPositionSymbol Ω τ hτ) (memLp_dampedPositionFunction Ω hfinite τ) ξ

theorem dampedPositionOperator_rows (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ) (f : FreeL2 d) :
    dampedPositionOperator Ω τ hτ f =ᵐ[volume]
      fun ξ => ⟪dampedPositionRow Ω hfinite τ hτ ξ, f⟫_ℂ :=
  fourierConjugateSymbol_rows (dampedPositionSymbol Ω τ hτ)
    (memLp_dampedPositionFunction Ω hfinite τ) (conj_dampedPositionFunction Ω τ) f

theorem dampedPositionRow_conj_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ) (ξ : Point d) :
    dampedPositionRow Ω hfinite τ hτ ξ =ᵐ[volume] fun η =>
      (starRingEnd ℂ) ((dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) *
        positionKernel Ω ξ η) := by
  have h := symbolRow_conj_kernel (dampedPositionSymbol Ω τ hτ)
    (memLp_dampedPositionFunction Ω hfinite τ) (integrable_dampedPositionFunction Ω hfinite τ)
    (conj_dampedPositionFunction Ω τ) ξ
  refine h.trans (Filter.Eventually.of_forall fun η => ?_)
  change (starRingEnd ℂ) (𝓕 (dampedPositionFunction Ω τ) (ξ - η)) = _
  rw [fourier_dampedPositionFunction Ω hfinite τ]
  rfl

theorem dampedPositionOperator_kernel_full (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ) (f : FreeL2 d) :
    dampedPositionOperator Ω τ hτ f =ᵐ[volume] fun ξ =>
      ∫ η, (dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) *
        positionKernel Ω ξ η * f η :=
  rows_integralKernel _ (dampedPositionRow Ω hfinite τ hτ) _
    (dampedPositionOperator_rows Ω hfinite hτ) (dampedPositionRow_conj_kernel Ω hfinite hτ) f

theorem dampedPositionSandwich_hilbertSchmidtSq_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (l r : BoundedSymbol (Point d)) :
    hilbertSchmidtSq ((l.operator volume).comp
      ((dampedPositionOperator Ω τ hτ).comp (r.operator volume))) =
      ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
        (‖l.symbol ξ * ((dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) *
          positionKernel Ω ξ η) * r.symbol η‖ ^ 2) :=
  multiplierSandwich_hilbertSchmidtSq_eq l r _ (dampedPositionRow Ω hfinite τ hτ) _
    (dampedPositionOperator_rows Ω hfinite hτ) (dampedPositionRow_conj_kernel Ω hfinite hτ)

end HighDimensionalNeumannPolya
