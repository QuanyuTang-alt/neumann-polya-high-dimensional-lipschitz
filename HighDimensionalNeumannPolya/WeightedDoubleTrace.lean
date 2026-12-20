module

public import HighDimensionalNeumannPolya.DoubleTraceCompression

/-!
Actual rows and the two-variable kernel trace of the root-weighted
double momentum commutator. Joint measurability and Hilbert--Schmidt
finiteness precede every trace and product integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def weightedDoubleKernel (Ω : Opens (Point d)) (k : ℝ → ℝ) (t : ℝ)
    (ξ η : Point d) : ℂ :=
  (k (shellX d t ξ) : ℂ) * (momentumLength (η - ξ) ^ 2 : ℂ) *
    positionKernel Ω ξ η * (k (shellX d t η) : ℂ)

theorem measurable_positionKernel_joint (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    Measurable (Function.uncurry (positionKernel Ω)) :=
  ((continuous_fourierIntegral (integrable_positionIndicator Ω hfinite)).comp
    (continuous_fst.sub continuous_snd)).measurable

theorem measurable_weightedDoubleKernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {k : ℝ → ℝ} (hk : Measurable k) (t : ℝ) :
    Measurable (Function.uncurry (weightedDoubleKernel Ω k t)) := by
  unfold weightedDoubleKernel
  have hx := (continuous_shellX d t).measurable
  have hr : Measurable (fun z : Point d × Point d => momentumLength (z.2 - z.1)) :=
    (continuous_momentumLength.comp (continuous_snd.sub continuous_fst)).measurable
  have hk₁ : Measurable (fun z : Point d × Point d => (k (shellX d t z.1) : ℂ)) :=
    Complex.measurable_ofReal.comp (hk.comp (hx.comp measurable_fst))
  have hk₂ : Measurable (fun z : Point d × Point d => (k (shellX d t z.2) : ℂ)) :=
    Complex.measurable_ofReal.comp (hk.comp (hx.comp measurable_snd))
  have hrC : Measurable (fun z : Point d × Point d =>
      (momentumLength (z.2 - z.1) : ℂ) ^ 2) :=
    (Complex.measurable_ofReal.comp hr).pow_const 2
  exact ((hk₁.mul hrC).mul (measurable_positionKernel_joint Ω hfinite)).mul hk₂

def weightedDoubleRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (t : ℝ) : Point d → FreeL2 d :=
  multiplierSandwichRow (shellProfileSymbol k C 0 h hk t)
    (shellProfileSymbol k C 0 h hk t) (shellDoubleCommutatorRow Ω hfinite t)

theorem weightedDouble_rows (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (t : ℝ) (f : FreeL2 d) :
    weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t f =ᵐ[volume]
      fun ξ => ⟪weightedDoubleRow Ω hfinite h hk t ξ, f⟫_ℂ :=
  multiplierSandwich_rows _ _ _ _ (shellDoubleCommutator_rows Ω hfinite t) f

theorem weightedDoubleRow_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (t : ℝ) (ξ : Point d) :
    weightedDoubleRow Ω hfinite h hk t ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (weightedDoubleKernel Ω k t ξ η) := by
  apply (multiplierSandwichRow_coeFn _ _ _ _
    (shellDoubleCommutatorRow_coeFn Ω hfinite t) ξ).trans
  exact Filter.Eventually.of_forall fun η => by
    change (starRingEnd ℂ) ((k (shellX d t ξ) : ℂ) *
      shellDoubleCommutatorKernel Ω t ξ η * (k (shellX d t η) : ℂ)) = _
    by_cases hξ : 0 < shellX d t ξ
    · by_cases hη : 0 < shellX d t η
      · rw [shellDoubleCommutatorKernel_of_pos Ω t ξ η hξ hη]
        simp only [weightedDoubleKernel, mul_assoc]
      · simp only [weightedDoubleKernel, h.zero _ (le_of_not_gt hη),
          Complex.ofReal_zero, mul_zero, map_zero]
    · simp only [weightedDoubleKernel, h.zero _ (le_of_not_gt hξ),
        Complex.ofReal_zero, zero_mul, map_zero]

def positionRightMultiplierRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (m : BoundedSymbol (Point d)) : Point d → FreeL2 d :=
  multiplierSandwichRow unitSymbol m.conjugate (positionRow Ω hfinite)

theorem positionRightMultiplier_rows (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (m : BoundedSymbol (Point d)) (f : FreeL2 d) :
    (positionProjection Ω * m.conjugate.operator volume) f =ᵐ[volume]
      fun ξ => ⟪positionRightMultiplierRow Ω hfinite m ξ, f⟫_ℂ := by
  simpa only [unitSymbol_operator, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.mul_def, positionRightMultiplierRow] using
    multiplierSandwich_rows unitSymbol m.conjugate _ _
      (positionProjection_rows Ω hfinite) f

theorem positionRightMultiplierRow_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (m : BoundedSymbol (Point d)) (ξ : Point d) :
    positionRightMultiplierRow Ω hfinite m ξ =ᵐ[volume] fun η =>
      (starRingEnd ℂ) (positionKernel Ω ξ η * (starRingEnd ℂ) (m.symbol η)) := by
  simpa only [positionRightMultiplierRow, unitSymbol, one_mul, BoundedSymbol.conjugate] using
    multiplierSandwichRow_coeFn unitSymbol m.conjugate _ _
      (positionRow_conj_kernel Ω hfinite) ξ

theorem operatorTrace_multiplier_position_double_kernel
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (m : BoundedSymbol (Point d)) (hi : Integrable (fun ξ => ‖m.symbol ξ‖ ^ 2))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (m.operator volume * positionProjection Ω *
      weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t) ∧
    operatorTrace (m.operator volume * positionProjection Ω *
      weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t) =
      ∫ ξ : Point d, ∫ η : Point d,
        ⟪positionKernel Ω ξ η * (starRingEnd ℂ) (m.symbol η),
          weightedDoubleKernel Ω k t ξ η⟫_ℂ := by
  have hFP := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m hi
  have hD := (weightedShellDoubleCommutator_heat_le Ω hfinite hpos h hk hroot hd
    ht ht1).trans_lt ENNReal.ofReal_lt_top
  have hA : IsHilbertSchmidt (positionProjection Ω * m.conjugate.operator volume) := by
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      (positionProjection_selfAdjoint Ω).adjoint_eq, m.adjoint_operator] using hFP.adjoint
  have hK : Measurable (fun z : Point d × Point d =>
      positionKernel Ω z.1 z.2 * (starRingEnd ℂ) (m.symbol z.2)) :=
    (measurable_positionKernel_joint Ω hfinite).mul
      ((Complex.continuous_conj.measurable.comp m.measurable).comp measurable_snd)
  have he := operatorTrace_adjoint_mul_eq_integral_kernel hA hD
    (positionRightMultiplierRow Ω hfinite m) (weightedDoubleRow Ω hfinite h hk t)
    _ _ (positionRightMultiplier_rows Ω hfinite m) (weightedDouble_rows Ω hfinite h hk t)
    (positionRightMultiplierRow_coeFn Ω hfinite m) (weightedDoubleRow_coeFn Ω hfinite h hk t)
    hK (measurable_weightedDoubleKernel Ω hfinite hk t)
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    ← m.adjoint_operator, ContinuousLinearMap.adjoint_adjoint,
    (positionProjection_selfAdjoint Ω).adjoint_eq] using he

theorem scalar_kernel_pairing (a b r : ℝ) (z w : ℂ) :
    ⟪z * (starRingEnd ℂ) w, (a : ℂ) * (r : ℂ) ^ 2 * z * (b : ℂ)⟫_ℂ =
      w * ((a * b * r ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = w * ((a : ℂ) * (b : ℂ) * (r : ℂ) ^ 2) *
        (z * (starRingEnd ℂ) z) := by
      simp only [RCLike.inner_apply, map_mul, starRingEnd_self_apply]
      ring
    _ = _ := by
      rw [Complex.mul_conj']
      push_cast
      ring

theorem multiplier_position_double_pairing_integrable
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (m : BoundedSymbol (Point d)) (hi : Integrable (fun ξ => ‖m.symbol ξ‖ ^ 2))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Integrable (fun z : Point d × Point d =>
      m.symbol z.2 * ((k (shellX d t z.1) * k (shellX d t z.2) *
        momentumLength (z.2 - z.1) ^ 2 * ‖positionKernel Ω z.1 z.2‖ ^ 2 : ℝ) : ℂ))
        (volume.prod volume) := by
  have hFP := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m hi
  have hD := (weightedShellDoubleCommutator_heat_le Ω hfinite hpos h hk hroot hd
    ht ht1).trans_lt ENNReal.ofReal_lt_top
  have hA : IsHilbertSchmidt (positionProjection Ω * m.conjugate.operator volume) := by
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      (positionProjection_selfAdjoint Ω).adjoint_eq, m.adjoint_operator] using hFP.adjoint
  have hK : Measurable (fun z : Point d × Point d =>
      positionKernel Ω z.1 z.2 * (starRingEnd ℂ) (m.symbol z.2)) :=
    (measurable_positionKernel_joint Ω hfinite).mul
      ((Complex.continuous_conj.measurable.comp m.measurable).comp measurable_snd)
  have hp := kernel_pairing_integrable hA hD
    (positionRightMultiplierRow Ω hfinite m) (weightedDoubleRow Ω hfinite h hk t)
    _ _ (positionRightMultiplier_rows Ω hfinite m) (weightedDouble_rows Ω hfinite h hk t)
    (positionRightMultiplierRow_coeFn Ω hfinite m) (weightedDoubleRow_coeFn Ω hfinite h hk t)
    hK (measurable_weightedDoubleKernel Ω hfinite hk t)
  simpa only [weightedDoubleKernel, Complex.ofReal_pow, scalar_kernel_pairing] using hp

theorem operatorTrace_multiplier_position_double_eq_scalar
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (m : BoundedSymbol (Point d)) (hi : Integrable (fun ξ => ‖m.symbol ξ‖ ^ 2))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    operatorTrace (m.operator volume * positionProjection Ω *
      weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t) =
      ∫ z : Point d × Point d,
        m.symbol z.2 * ((k (shellX d t z.1) * k (shellX d t z.2) *
          momentumLength (z.2 - z.1) ^ 2 * ‖positionKernel Ω z.1 z.2‖ ^ 2 : ℝ) : ℂ)
            ∂volume.prod volume := by
  rw [(operatorTrace_multiplier_position_double_kernel Ω hfinite hpos hd m hi
    h hk hroot ht ht1).2]
  simp only [weightedDoubleKernel, scalar_kernel_pairing]
  exact (integral_prod _ (multiplier_position_double_pairing_integrable Ω hfinite hpos hd
    m hi h hk hroot ht ht1)).symm

end HighDimensionalNeumannPolya
