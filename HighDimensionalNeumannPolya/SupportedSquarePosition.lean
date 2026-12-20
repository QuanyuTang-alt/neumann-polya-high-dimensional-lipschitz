module

public import HighDimensionalNeumannPolya.SupportedDampedOperator

/-!
The supported q P operator is realized by bounded momentum double
commutators on a larger shell. The enlargement is identically one on
the actual endpoint supports, so its kernel is the literal q P.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def supportedMomentumShellTime (ε : ℝ≥0) (t : ℝ) : ℝ :=
  (2 * Real.pi * (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ)) ^ 2 + 1 - (d : ℝ) / 2

theorem frozenSupport_largerShell_pos (ε : ℝ≥0) (t : ℝ) (ξ : Point d)
    (hx : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ) :
    0 < shellX d (supportedMomentumShellTime (d := d) ε t) ξ := by
  have hR : ‖ξ‖ ≤ frozenFrequencyRadius ε ((d : ℝ) / 2) t := by
    by_contra h
    exact (not_lt_of_ge hx) (frozenXSymbol_neg_outside ε _ t ξ (lt_of_not_ge h))
  have hm := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 2 * Real.pi)
  rw [← norm_physicalMomentum] at hm
  have hsq := pow_le_pow_left₀ (norm_nonneg (physicalMomentum ξ)) hm 2
  unfold shellX supportedMomentumShellTime
  linarith only [hsq]

def supportedSquarePositionOperator (Ω : Opens (Point d))
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  ((supportedPolynomialBoundedSymbol hf hsf).operator volume).comp
    ((shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) ε t)).comp
      ((supportedPolynomialBoundedSymbol hg hsg).operator volume))

def supportedSquarePositionKernel (Ω : Opens (Point d)) (f g : Point d → ℝ)
    (ξ η : Point d) : ℂ :=
  (physicalRealSymbol f ξ : ℂ) *
    ((momentumLength (ξ - η) ^ 2 : ℂ) * positionKernel Ω ξ η) *
      (physicalRealSymbol g η : ℂ)

theorem supportedSquarePositionKernel_eq_sandwich (Ω : Opens (Point d))
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g) (ξ η : Point d) :
    (supportedPolynomialBoundedSymbol hf hsf).symbol ξ *
      shellDoubleCommutatorKernel Ω (supportedMomentumShellTime (d := d) ε t) ξ η *
        (supportedPolynomialBoundedSymbol hg hsg).symbol η =
      supportedSquarePositionKernel Ω f g ξ η := by
  change (physicalRealSymbol f ξ : ℂ) * _ * (physicalRealSymbol g η : ℂ) = _
  by_cases hx : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · by_cases hy : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t η
    · rw [shellDoubleCommutatorKernel_of_pos Ω _ ξ η
        (frozenSupport_largerShell_pos ε t ξ hx) (frozenSupport_largerShell_pos ε t η hy)]
      unfold supportedSquarePositionKernel
      have hneg : momentumLength (η - ξ) = momentumLength (ξ - η) := by
        rw [show η - ξ = -(ξ - η) by abel, momentumLength_neg]
      rw [hneg]
    · have hy' : physicalRealSymbol g η = 0 := by
        apply hsg
        rw [physicalXSymbol_physicalMomentum]
        exact lt_of_not_ge hy
      simp only [supportedSquarePositionKernel, hy', Complex.ofReal_zero, mul_zero]
  · have hx' : physicalRealSymbol f ξ = 0 := by
      apply hsf
      rw [physicalXSymbol_physicalMomentum]
      exact lt_of_not_ge hx
    simp only [supportedSquarePositionKernel, hx', Complex.ofReal_zero, zero_mul]

def supportedSquarePositionRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g) :
    Point d → FreeL2 d :=
  multiplierSandwichRow (supportedPolynomialBoundedSymbol hf hsf)
    (supportedPolynomialBoundedSymbol hg hsg)
      (shellDoubleCommutatorRow Ω hfinite (supportedMomentumShellTime (d := d) ε t))

theorem supportedSquarePositionOperator_rows (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g) (u : FreeL2 d) :
    supportedSquarePositionOperator Ω hf hg hsf hsg u =ᵐ[volume]
      fun ξ => ⟪supportedSquarePositionRow Ω hfinite hf hg hsf hsg ξ, u⟫_ℂ :=
  multiplierSandwich_rows _ _ _ _ (shellDoubleCommutator_rows Ω hfinite _) u

theorem supportedSquarePositionRow_conj_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g) (ξ : Point d) :
    supportedSquarePositionRow Ω hfinite hf hg hsf hsg ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (supportedSquarePositionKernel Ω f g ξ η) := by
  have h := multiplierSandwichRow_coeFn (supportedPolynomialBoundedSymbol hf hsf)
    (supportedPolynomialBoundedSymbol hg hsg) _ _
      (shellDoubleCommutatorRow_coeFn Ω hfinite (supportedMomentumShellTime (d := d) ε t)) ξ
  exact h.trans (Filter.Eventually.of_forall fun η => by
    dsimp only
    rw [supportedSquarePositionKernel_eq_sandwich Ω hf hg hsf hsg ξ η])

theorem supportedSquarePositionOperator_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g) (u : FreeL2 d) :
    supportedSquarePositionOperator Ω hf hg hsf hsg u =ᵐ[volume]
      fun ξ => ∫ η, supportedSquarePositionKernel Ω f g ξ η * u η :=
  rows_integralKernel _ (supportedSquarePositionRow Ω hfinite hf hg hsf hsg) _
    (supportedSquarePositionOperator_rows Ω hfinite hf hg hsf hsg)
    (supportedSquarePositionRow_conj_kernel Ω hfinite hf hg hsf hsg) u

theorem measurable_supportedSquarePositionKernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Measurable (Function.uncurry (supportedSquarePositionKernel Ω f g)) := by
  have hq : Measurable (fun z : Point d × Point d => (momentumLength (z.1 - z.2) : ℂ) ^ 2) :=
    (Complex.measurable_ofReal.comp
      (continuous_momentumLength.comp (continuous_fst.sub continuous_snd)).measurable).pow_const 2
  exact ((Complex.measurable_ofReal.comp
    ((contDiff_physicalRealSymbol hf).continuous.measurable.comp measurable_fst)).mul
      (hq.mul
        (measurable_positionKernel_joint Ω hfinite))).mul
          (Complex.measurable_ofReal.comp
            ((contDiff_physicalRealSymbol hg).continuous.measurable.comp measurable_snd))

end HighDimensionalNeumannPolya
