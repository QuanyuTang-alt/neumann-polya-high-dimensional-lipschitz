module

public import HighDimensionalNeumannPolya.FrozenSource

/-!
The position projection is constructed as Fourier conjugation of actual
indicator multiplication. Its compression to the coefficient space is
the Gram operator of the actual Fourier restriction.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def positionSymbol (Ω : Opens (Point d)) : BoundedSymbol (Point d) where
  symbol := (Ω : Set (Point d)).indicator (fun _ => (1 : ℂ))
  measurable := measurable_const.indicator Ω.isOpen.measurableSet
  bound := 1
  norm_le x := by
    by_cases hx : x ∈ (Ω : Set (Point d)) <;> simp [hx]

def positionMultiplier (Ω : Opens (Point d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  (positionSymbol Ω).operator volume

theorem positionMultiplier_coeFn (Ω : Opens (Point d)) (f : FreeL2 d) :
    positionMultiplier Ω f =ᵐ[volume]
      (Ω : Set (Point d)).indicator (f : Point d → ℂ) := by
  filter_upwards [(positionSymbol Ω).operator_coeFn volume f] with x hx
  change (positionSymbol Ω).operator volume f x = _
  rw [hx]
  by_cases h : x ∈ (Ω : Set (Point d)) <;> simp [positionSymbol, h]

theorem positionMultiplier_selfAdjoint (Ω : Opens (Point d)) :
    IsSelfAdjoint (positionMultiplier Ω) :=
  (positionSymbol Ω).operator_selfAdjoint volume (fun x => by
    by_cases h : x ∈ (Ω : Set (Point d)) <;> simp [positionSymbol, h])

theorem positionMultiplier_idempotent (Ω : Opens (Point d)) :
    positionMultiplier Ω * positionMultiplier Ω = positionMultiplier Ω := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [positionMultiplier_coeFn Ω (positionMultiplier Ω f),
    positionMultiplier_coeFn Ω f] with x hmf hf
  change positionMultiplier Ω (positionMultiplier Ω f) x = positionMultiplier Ω f x
  rw [hmf, hf]
  by_cases h : x ∈ (Ω : Set (Point d)) <;> simp [h, hf]

theorem inner_positionMultiplier (Ω : Opens (Point d)) (f g : FreeL2 d) :
    ⟪f, positionMultiplier Ω g⟫_ℂ = ⟪restriction Ω f, restriction Ω g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, (Ω : Set (Point d)).indicator (fun x => inner ℂ (f x) (g x)) x := by
      apply integral_congr_ae
      filter_upwards [positionMultiplier_coeFn Ω g] with x hx
      rw [hx]
      by_cases h : x ∈ (Ω : Set (Point d)) <;> simp [h]
    _ = ∫ x in (Ω : Set (Point d)), inner ℂ (f x) (g x) :=
      integral_indicator Ω.isOpen.measurableSet
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [restriction_coeFn Ω f, restriction_coeFn Ω g] with x hf hg
      rw [hf, hg]

def positionProjection (Ω : Opens (Point d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  (fourierCLM ℂ (FreeL2 d)).comp
    ((positionMultiplier Ω).comp (fourierInvCLM ℂ (FreeL2 d)))

theorem positionProjection_apply (Ω : Opens (Point d)) (f : FreeL2 d) :
    positionProjection Ω f = 𝓕 (positionMultiplier Ω (𝓕⁻ f)) := rfl

theorem inner_positionProjection (Ω : Opens (Point d)) (f g : FreeL2 d) :
    ⟪f, positionProjection Ω g⟫_ℂ =
      ⟪fourierRestriction Ω f, fourierRestriction Ω g⟫_ℂ := by
  rw [positionProjection_apply]
  calc
    _ = ⟪𝓕 (𝓕⁻ f : FreeL2 d), 𝓕 (positionMultiplier Ω (𝓕⁻ g))⟫_ℂ := by
      rw [fourier_fourierInv_eq]
    _ = ⟪𝓕⁻ f, positionMultiplier Ω (𝓕⁻ g)⟫_ℂ := Lp.inner_fourier_eq _ _
    _ = _ := inner_positionMultiplier Ω _ _

theorem positionProjection_selfAdjoint (Ω : Opens (Point d)) :
    IsSelfAdjoint (positionProjection Ω) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪positionProjection Ω f, g⟫_ℂ = ⟪f, positionProjection Ω g⟫_ℂ
  rw [← inner_conj_symm, inner_positionProjection, inner_positionProjection,
    inner_conj_symm]

theorem positionProjection_idempotent (Ω : Opens (Point d)) :
    positionProjection Ω * positionProjection Ω = positionProjection Ω := by
  apply ContinuousLinearMap.ext
  intro f
  change positionProjection Ω (positionProjection Ω f) = positionProjection Ω f
  simp only [positionProjection_apply, fourierInv_fourier_eq]
  have hm := congrArg (fun A : FreeL2 d →L[ℂ] FreeL2 d => A (𝓕⁻ f))
    (positionMultiplier_idempotent Ω)
  change positionMultiplier Ω (positionMultiplier Ω (𝓕⁻ f)) =
    positionMultiplier Ω (𝓕⁻ f) at hm
  rw [hm]

theorem norm_positionProjection_apply_le (Ω : Opens (Point d)) (f : FreeL2 d) :
    ‖positionProjection Ω f‖ ≤ ‖f‖ := by
  rw [positionProjection_apply, Lp.norm_fourier_eq]
  exact ((positionSymbol Ω).norm_applyL2_le volume (𝓕⁻ f)).trans_eq
    (by simp [positionSymbol, ← Lp.norm_fourier_eq (𝓕⁻ f), fourier_fourierInv_eq])

def coefficientInclusion (R : ℝ≥0) :
    frequencySpace (d := d) R →L[ℂ] FreeL2 d := (frequencySpace R).subtypeL

theorem coefficientGram_eq_compression (Ω : Opens (Point d)) (R : ℝ≥0) :
    FrozenTrial.gram (coefficientRestriction Ω R) =
      (coefficientInclusion R).adjoint.comp
        ((positionProjection Ω).comp (coefficientInclusion R)) := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  change ⟪f, (coefficientRestriction Ω R).adjoint (coefficientRestriction Ω R g)⟫_ℂ =
    ⟪f, (coefficientInclusion R).adjoint (positionProjection Ω g.val)⟫_ℂ
  calc
    _ = ⟪coefficientRestriction Ω R f, coefficientRestriction Ω R g⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ⟪f.val, positionProjection Ω g.val⟫_ℂ :=
      (inner_positionProjection Ω f.val g.val).symm
    _ = _ := (ContinuousLinearMap.adjoint_inner_right
      (coefficientInclusion R) f (positionProjection Ω g.val)).symm

end HighDimensionalNeumannPolya.ComplexNeumann
