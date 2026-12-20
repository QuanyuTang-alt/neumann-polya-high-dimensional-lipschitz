module

public import HighDimensionalNeumannPolya.KernelRowOperations
public import HighDimensionalNeumannPolya.ShellMultiplier
public import HighDimensionalNeumannPolya.MomentumKernel
public import HighDimensionalNeumannPolya.IndicatorSpectrum

/-!
The whole-space double momentum commutator localized to the positive
shell. Its bounded coordinate multipliers agree with physical momentum
where either square-root outside factor can be nonzero.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def shellMomentumSymbol (t : ℝ) (i : Fin d) : BoundedSymbol (Point d) where
  symbol := {ξ : Point d | 0 < shellX d t ξ}.indicator
    (fun ξ => (physicalMomentum ξ i : ℂ))
  measurable := (by
    unfold physicalMomentum
    fun_prop : Measurable fun ξ : Point d => (physicalMomentum ξ i : ℂ)).indicator
      (isOpen_lt continuous_const (continuous_shellX d t)).measurableSet
  bound := ⟨|(d : ℝ) / 2 + t| + 1, by positivity⟩
  norm_le ξ := by
    by_cases hx : 0 < shellX d t ξ
    · rw [indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
      have hi : |physicalMomentum ξ i| ≤ ‖physicalMomentum ξ‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (physicalMomentum ξ) i
      have hm : ‖physicalMomentum ξ‖ ≤ |(d : ℝ) / 2 + t| + 1 := by
        unfold shellX at hx
        nlinarith only [hx, norm_nonneg (physicalMomentum ξ),
          le_abs_self ((d : ℝ) / 2 + t), abs_nonneg ((d : ℝ) / 2 + t)]
      exact hi.trans hm
    · rw [indicator_of_notMem hx, norm_zero]
      change 0 ≤ |(d : ℝ) / 2 + t| + 1
      positivity

theorem shellMomentumSymbol_of_pos (t : ℝ) (i : Fin d) (ξ : Point d)
    (hx : 0 < shellX d t ξ) :
    (shellMomentumSymbol t i).symbol ξ = momentumSymbol i ξ := by
  change {ξ : Point d | 0 < shellX d t ξ}.indicator
    (fun ξ => (physicalMomentum ξ i : ℂ)) ξ = _
  rw [indicator_of_mem hx]
  rfl

def shellDoubleCommutator (Ω : Opens (Point d)) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  ∑ i : Fin d, multiplierCommutator (shellMomentumSymbol t i)
    (multiplierCommutator (shellMomentumSymbol t i) (positionProjection Ω))

theorem multiplierCommutator_twice (m : BoundedSymbol (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) :
    multiplierCommutator m (multiplierCommutator m A) =
      m.operator volume * m.operator volume * A + A * (m.operator volume * m.operator volume) -
        (2 : ℂ) • (m.operator volume * A * m.operator volume) := by
  change m.operator volume * (m.operator volume * A - A * m.operator volume) -
    (m.operator volume * A - A * m.operator volume) * m.operator volume = _
  have htwo (T : FreeL2 d →L[ℂ] FreeL2 d) : (2 : ℂ) • T = T + T := by
    apply ContinuousLinearMap.ext
    intro f
    change (2 : ℂ) • T f = T f + T f
    module
  rw [htwo]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

theorem shellDoubleCommutator_eq_momentum_squares (Ω : Opens (Point d)) (t : ℝ) :
    shellDoubleCommutator Ω t =
      ∑ i : Fin d,
        ((shellMomentumSymbol t i).operator volume * (shellMomentumSymbol t i).operator volume *
            positionProjection Ω +
          positionProjection Ω *
            ((shellMomentumSymbol t i).operator volume * (shellMomentumSymbol t i).operator volume) -
          (2 : ℂ) • ((shellMomentumSymbol t i).operator volume * positionProjection Ω *
            (shellMomentumSymbol t i).operator volume)) := by
  simp only [shellDoubleCommutator, multiplierCommutator_twice]

def shellDoubleCommutatorRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (t : ℝ) (ξ : Point d) : FreeL2 d :=
  ∑ i : Fin d, multiplierCommutatorRow (shellMomentumSymbol t i)
    (multiplierCommutatorRow (shellMomentumSymbol t i) (positionRow Ω hfinite)) ξ

def shellDoubleCommutatorKernel (Ω : Opens (Point d)) (t : ℝ)
    (ξ η : Point d) : ℂ :=
  ∑ i : Fin d, ((shellMomentumSymbol t i).symbol ξ -
    (shellMomentumSymbol t i).symbol η) ^ 2 * positionKernel Ω ξ η

theorem shellDoubleCommutator_rows (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (t : ℝ) (f : FreeL2 d) :
    shellDoubleCommutator Ω t f =ᵐ[volume]
      fun ξ => ⟪shellDoubleCommutatorRow Ω hfinite t ξ, f⟫_ℂ := by
  let A := fun i : Fin d => multiplierCommutator (shellMomentumSymbol t i)
    (multiplierCommutator (shellMomentumSymbol t i) (positionProjection Ω))
  let r := fun i : Fin d => multiplierCommutatorRow (shellMomentumSymbol t i)
    (multiplierCommutatorRow (shellMomentumSymbol t i) (positionRow Ω hfinite))
  have hi (i : Fin d) : A i f =ᵐ[volume] fun ξ => ⟪r i ξ, f⟫_ℂ :=
    multiplierCommutator_rows _ _ _ (multiplierCommutator_rows _ _ _
      (positionProjection_rows Ω hfinite)) f
  have hall := ae_all_iff.mpr hi
  simp only [shellDoubleCommutator, sum_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => A i f), hall]
    with ξ hs hi
  change (∑ i : Fin d, A i f) ξ = _
  rw [hs]
  simp_rw [hi]
  simp only [shellDoubleCommutatorRow, r, sum_inner]

theorem shellDoubleCommutatorRow_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (t : ℝ) (ξ : Point d) :
    shellDoubleCommutatorRow Ω hfinite t ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (shellDoubleCommutatorKernel Ω t ξ η) := by
  let r := fun i : Fin d => multiplierCommutatorRow (shellMomentumSymbol t i)
    (multiplierCommutatorRow (shellMomentumSymbol t i) (positionRow Ω hfinite))
  have hi (i : Fin d) : r i ξ =ᵐ[volume] fun η => (starRingEnd ℂ)
      (((shellMomentumSymbol t i).symbol ξ - (shellMomentumSymbol t i).symbol η) ^ 2 *
        positionKernel Ω ξ η) := by
    have h := multiplierCommutatorRow_coeFn (shellMomentumSymbol t i) _
      (fun ξ η => ((shellMomentumSymbol t i).symbol ξ -
        (shellMomentumSymbol t i).symbol η) * positionKernel Ω ξ η)
      (multiplierCommutatorRow_coeFn _ _ _ (positionRow_conj_kernel Ω hfinite)) ξ
    simpa only [pow_two, mul_assoc] using h
  have hall := ae_all_iff.mpr hi
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => r i ξ), hall]
    with η hs hi
  change (∑ i : Fin d, r i ξ) η = _
  rw [hs]
  simp_rw [hi]
  rw [shellDoubleCommutatorKernel, map_sum]

theorem shellDoubleCommutatorKernel_of_pos (Ω : Opens (Point d)) (t : ℝ)
    (ξ η : Point d) (hξ : 0 < shellX d t ξ) (hη : 0 < shellX d t η) :
    shellDoubleCommutatorKernel Ω t ξ η =
      (momentumLength (η - ξ) ^ 2 : ℂ) * positionKernel Ω ξ η := by
  unfold shellDoubleCommutatorKernel
  simp_rw [shellMomentumSymbol_of_pos t _ ξ hξ, shellMomentumSymbol_of_pos t _ η hη]
  rw [← Finset.sum_mul, sum_momentumSymbol_sub_sq]
  congr 1
  rw [momentumLength, norm_sub_rev]
  push_cast
  ring

def weightedShellDoubleCommutator (Ω : Opens (Point d))
    (k : BoundedSymbol (Point d)) (t : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  (k.operator volume).comp ((shellDoubleCommutator Ω t).comp (k.operator volume))

theorem weightedShellDoubleCommutator_hilbertSchmidtSq_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    hilbertSchmidtSq (weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t) =
      ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
        (‖(k (shellX d t ξ) : ℂ) * (momentumLength (η - ξ) ^ 2 : ℂ) *
          positionKernel Ω ξ η * (k (shellX d t η) : ℂ)‖ ^ 2) := by
  rw [weightedShellDoubleCommutator, multiplierSandwich_hilbertSchmidtSq_eq
    _ _ _ (shellDoubleCommutatorRow Ω hfinite t) _
    (shellDoubleCommutator_rows Ω hfinite t) (shellDoubleCommutatorRow_coeFn Ω hfinite t)]
  apply lintegral_congr
  intro ξ
  apply lintegral_congr
  intro η
  by_cases hξ : 0 < shellX d t ξ
  · by_cases hη : 0 < shellX d t η
    · rw [shellDoubleCommutatorKernel_of_pos Ω t ξ η hξ hη]
      simp only [shellProfileSymbol, mul_assoc]
    · simp only [shellProfileSymbol, h.zero _ (le_of_not_gt hη),
        Complex.ofReal_zero, mul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  · simp only [shellProfileSymbol, h.zero _ (le_of_not_gt hξ),
      Complex.ofReal_zero, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)]

end HighDimensionalNeumannPolya
