module

public import HighDimensionalNeumannPolya.GeneralShellDoubleCommutator
public import HighDimensionalNeumannPolya.AngularSupportedAverage
public import HighDimensionalNeumannPolya.SingleSupportedPositionTrace

/-!
The actual same-edge squared displacement insertion in a damped
position kernel. Bounded retained endpoint symbols suffice. The
intrinsic square is bounded by the fourth displacement moment, and
the single position-projection pairing by the second moment.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def dampedSquareSandwich (Ω : Opens (Point d)) (β : ℝ≥0) (t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d)) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  l.operator volume * momentumDoubleCommutator
    (supportedMomentumShellTime (d := d) β t) (dampedPositionOperator Ω τ hτ) *
      u.operator volume

def dampedSquareKernel (Ω : Opens (Point d)) (τ : ℝ≥0)
    (l u : BoundedSymbol (Point d)) (ξ η : Point d) : ℂ :=
  l.symbol ξ * ((momentumLength (η - ξ) ^ 2 : ℂ) *
    ((dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) *
      positionKernel Ω ξ η)) * u.symbol η

def dampedSquareRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (β : ℝ≥0) (t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d)) :
    Point d → FreeL2 d :=
  multiplierSandwichRow l u (momentumDoubleCommutatorRow
    (supportedMomentumShellTime (d := d) β t) (dampedPositionRow Ω hfinite τ hτ))

theorem dampedSquareSandwich_rows (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (β : ℝ≥0) (t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d)) (f : FreeL2 d) :
    dampedSquareSandwich Ω β t hτ l u f =ᵐ[volume]
      fun ξ => ⟪dampedSquareRow Ω hfinite β t hτ l u ξ, f⟫_ℂ := by
  change (l.operator volume).comp
    ((momentumDoubleCommutator _ _).comp (u.operator volume)) f =ᵐ[volume] _
  exact multiplierSandwich_rows _ _ _ _
    (momentumDoubleCommutator_rows _ _ _ (dampedPositionOperator_rows Ω hfinite hτ)) f

theorem dampedSquareRow_conj_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (β : ℝ≥0) (t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (ξ : Point d) :
    dampedSquareRow Ω hfinite β t hτ l u ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (dampedSquareKernel Ω τ l u ξ η) := by
  have h := multiplierSandwichRow_coeFn l u
    (momentumDoubleCommutatorRow (supportedMomentumShellTime (d := d) β t)
      (dampedPositionRow Ω hfinite τ hτ))
    (momentumDoubleCommutatorKernel (supportedMomentumShellTime (d := d) β t)
      (fun ξ η => (dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) *
        positionKernel Ω ξ η))
    (momentumDoubleCommutatorRow_coeFn (supportedMomentumShellTime (d := d) β t)
      _ _ (dampedPositionRow_conj_kernel Ω hfinite hτ)) ξ
  exact h.trans (Filter.Eventually.of_forall fun η => by
    dsimp only
    rw [momentumDoubleCommutator_supported_kernel β t l u hl hu]
    rfl)

theorem measurable_dampedSquareKernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (τ : ℝ≥0)
    (l u : BoundedSymbol (Point d)) :
    Measurable (Function.uncurry (dampedSquareKernel Ω τ l u)) := by
  have hq : Continuous (fun z : Point d × Point d =>
      dampedDisplacement τ (momentumLength (z.1 - z.2) ^ 2)) := by
    unfold dampedDisplacement
    exact (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_momentumLength.comp (continuous_fst.sub continuous_snd)).pow 2)))).div_const _
  have hQ : Measurable (fun z : Point d × Point d =>
      (momentumLength (z.2 - z.1) : ℂ) ^ 2) :=
    (Complex.measurable_ofReal.comp
      (continuous_momentumLength.comp (continuous_snd.sub continuous_fst)).measurable).pow_const 2
  exact ((l.measurable.comp measurable_fst).mul
    (hQ.mul
        ((Complex.measurable_ofReal.comp hq.measurable).mul
          (measurable_positionKernel_joint Ω hfinite)))).mul
            (u.measurable.comp measurable_snd)

theorem dampedSquareSandwich_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (β : ℝ≥0) (t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (f : FreeL2 d) :
    dampedSquareSandwich Ω β t hτ l u f =ᵐ[volume]
      fun ξ => ∫ η, dampedSquareKernel Ω τ l u ξ η * f η :=
  rows_integralKernel _ (dampedSquareRow Ω hfinite β t hτ l u) _
    (dampedSquareSandwich_rows Ω hfinite β t hτ l u)
    (dampedSquareRow_conj_kernel Ω hfinite β t hτ l u hl hu) f

theorem dampedSquareSandwich_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (β : ℝ≥0) (t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (e : Point d) :
    hilbertSchmidtSq (dampedSquareSandwich Ω β t hτ l u) ≤
      ENNReal.ofReal (((l.bound : ℝ) * u.bound) ^ 2) *
        frozenPositionKernelSq Ω β 0 4 t e := by
  rw [hilbertSchmidtSq_of_rows_kernel _ (dampedSquareRow Ω hfinite β t hτ l u) _
    (dampedSquareSandwich_rows Ω hfinite β t hτ l u)
    (dampedSquareRow_conj_kernel Ω hfinite β t hτ l u hl hu)]
  unfold frozenPositionKernelSq
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ξ
  apply lintegral_mono
  intro η
  dsimp only
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have he : momentumLength (ξ - η) = momentumLength (η - ξ) := by
    unfold momentumLength
    rw [norm_sub_rev]
  have hq := dampedDisplacement_sq_le (show 0 < (τ : ℝ) by exact_mod_cast hτ)
    (sq_nonneg (momentumLength (η - ξ)))
  rw [← pow_mul] at hq
  have hw := boundedSymbols_endpoint_product_sq_le β t l u hl hu e ξ η
  simp only [dampedSquareKernel, norm_mul, norm_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, he, ← pow_mul]
  calc
    _ = (‖l.symbol ξ‖ ^ 2 * ‖u.symbol η‖ ^ 2) *
        (momentumLength (η - ξ) ^ 4 * dampedDisplacement τ
          (momentumLength (η - ξ) ^ 2) ^ 2) * ‖positionKernel Ω ξ η‖ ^ 2 := by ring
    _ ≤ (((l.bound : ℝ) * u.bound) ^ 2 * frozenPolynomialOverlap β 0 t e (η - ξ) ξ) *
        (momentumLength (η - ξ) ^ 4 * momentumLength (η - ξ) ^ 4) *
          ‖positionKernel Ω ξ η‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hw
        (mul_le_mul_of_nonneg_left hq (pow_nonneg (momentumLength_nonneg _) 4))
        (mul_nonneg (pow_nonneg (momentumLength_nonneg _) 4) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (frozenPolynomialOverlap_nonneg β 0 t e (η - ξ) ξ)))
        (sq_nonneg _)
    _ = _ := by ring

theorem dampedSquareSandwich_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (β : ℝ≥0) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (β : ℝ) ^ 2| + 40 * β +
      1600 * (β : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0) :
    hilbertSchmidtSq (dampedSquareSandwich Ω β t hτ l u) ≤ ENNReal.ofReal
      ((((l.bound : ℝ) * u.bound) ^ 2 * frozenOverlapMassBound β 0 T *
        displacementGaussianHeatConstant (fullWeightExponent β / 32) 4) *
          relativeHeatMass Ω hfinite) := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have h := (dampedSquareSandwich_hilbertSchmidtSq_le Ω hfinite β t hτ l u hl hu e).trans
    (mul_le_mul' (le_refl _) (frozenPositionKernelSq_heat_le Ω hfinite hpos hd β 0
      (by norm_num : 1 ≤ 4) ht htT hp e he))
  rw [← ENNReal.ofReal_mul (sq_nonneg _)] at h
  exact h.trans_eq (by congr 1; unfold relativeHeatMass; ring)

end HighDimensionalNeumannPolya
