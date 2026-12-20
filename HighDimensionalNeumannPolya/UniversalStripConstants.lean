module

public import HighDimensionalNeumannPolya.FiniteCompressedMeasurability
public import HighDimensionalNeumannPolya.FiniteCompressedAverageAssembly
public import HighDimensionalNeumannPolya.FrozenSmoothDensity

/-! Fixed cutoff and universal constants for the one- and two-resolvent estimates. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace
namespace HighDimensionalNeumannPolya

theorem frozenBump_one (v : ℝ) (hv : v ∈ Icc (0:ℝ) (1/4)) : frozenBump v = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [hv.1, hv.2])

theorem frozenBump_zero_one : frozenBump 1 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

def singleStripConstant : ℝ :=
  (exists_finiteCompressedSignedTrace_line_average.{0,0}
    frozenBump_smooth (by norm_num : (0:ℝ)<1/4) frozenBump_one frozenBump_zero_one).choose

theorem singleStripConstant_pos : 0 < singleStripConstant :=
  (exists_finiteCompressedSignedTrace_line_average.{0,0}
    frozenBump_smooth (by norm_num : (0:ℝ)<1/4) frozenBump_one frozenBump_zero_one).choose_spec.1

theorem singleStripEstimate :
      ∀ (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K]
        [CompleteSpace H] [CompleteSpace K] [FiniteDimensional ℂ H] [FiniteDimensional ℂ K],
        ∀ (A : ℂ → H →L[ℂ] H) (C : K →L[ℂ] H) (a σ κ U : ℝ),
          0 ≤ a → |σ| = 1 → 0 < κ → 0 < U → U ≤ 1 →
          ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
            ∀ x y : ℝ, x ≤ y → x ∉ tsupport f → y ∉ tsupport f →
              (∀ s ∈ Icc x y, AnalyticAt ℂ A (s : ℂ)) →
              (∀ s ∈ Icc x y, IsSelfAdjoint (A (s : ℂ))) →
              (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
                DifferentiableAt ℂ A ((s : ℂ) + Complex.I * u)) →
              (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y, ∀ v,
                κ * u * ‖v‖ ^ 2 ≤ σ * (⟪v, A ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) →
                ‖∫ s in Icc x y, f s * finiteCompressedSignedTrace A C a σ (s : ℂ)‖ ≤
                  singleStripConstant * (κ * U)⁻¹ * a * hilbertSchmidtNorm C ^ 2 *
                    scaledDensityDerivativeCost f 2 U :=
  (exists_finiteCompressedSignedTrace_line_average.{0,0}
    frozenBump_smooth (by norm_num : (0:ℝ)<1/4) frozenBump_one frozenBump_zero_one).choose_spec.2

def pairStripConstant : ℝ :=
  (exists_finiteCompressedSignedPairTrace_line_average.{0,0,0,0}
    frozenBump_smooth (by norm_num : (0:ℝ)<1/4) frozenBump_one frozenBump_zero_one).choose

theorem pairStripConstant_pos : 0 < pairStripConstant :=
  (exists_finiteCompressedSignedPairTrace_line_average.{0,0,0,0}
    frozenBump_smooth (by norm_num : (0:ℝ)<1/4) frozenBump_one frozenBump_zero_one).choose_spec.1

theorem pairStripEstimate :
      ∀ (H₁ H₂ K₁ K₂ : Type)
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
        [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
        [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
        [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
        [FiniteDimensional ℂ K₁] [FiniteDimensional ℂ K₂],
        ∀ (A₁ : ℂ → H₁ →L[ℂ] H₁) (A₂ : ℂ → H₂ →L[ℂ] H₂)
          (C₁ : K₁ →L[ℂ] H₁) (C₂ : K₂ →L[ℂ] H₂) (U : K₂ →L[ℂ] K₁)
          (a σ₁ σ₂ κ h : ℝ),
          0 ≤ a → |σ₁| = 1 → |σ₂| = 1 → 0 < κ → 0 < h → h ≤ 1 →
          ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
            ∀ x y : ℝ, x ≤ y → x ∉ tsupport f → y ∉ tsupport f →
              (∀ s ∈ Icc x y, AnalyticAt ℂ A₁ (s : ℂ)) →
              (∀ s ∈ Icc x y, AnalyticAt ℂ A₂ (s : ℂ)) →
              (∀ s ∈ Icc x y, IsSelfAdjoint (A₁ (s : ℂ))) →
              (∀ s ∈ Icc x y, IsSelfAdjoint (A₂ (s : ℂ))) →
              (∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ Icc x y,
                DifferentiableAt ℂ A₁ ((s : ℂ) + Complex.I * u)) →
              (∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ Icc x y,
                DifferentiableAt ℂ A₂ ((s : ℂ) + Complex.I * u)) →
              (∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ Icc x y, ∀ v,
                κ * u * ‖v‖ ^ 2 ≤ σ₁ * (⟪v, A₁ ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) →
              (∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ Icc x y, ∀ v,
                κ * u * ‖v‖ ^ 2 ≤ σ₂ * (⟪v, A₂ ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) →
                ‖∫ s in Icc x y, f s *
                  finiteCompressedSignedPairTrace A₁ A₂ C₁ C₂ U a σ₁ σ₂ (s : ℂ)‖ ≤
                  pairStripConstant * (κ * h)⁻¹ ^ 2 * a ^ 2 *
                    hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2 *
                    scaledDensityDerivativeCost f 2 h :=
  (exists_finiteCompressedSignedPairTrace_line_average.{0,0,0,0}
    frozenBump_smooth (by norm_num : (0:ℝ)<1/4) frozenBump_one frozenBump_zero_one).choose_spec.2

end HighDimensionalNeumannPolya
