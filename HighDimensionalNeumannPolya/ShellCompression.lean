module

public import HighDimensionalNeumannPolya.ShellDoubleHeat
public import HighDimensionalNeumannPolya.FrequencyCompression

/-!
Exact compatibility of the square-root localized whole-space double
commutator with the manuscript's physical momentum commutator on the
actual band-limited coefficient space.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def shellProfileWeight (R : ℝ≥0) (k : ℝ → ℝ) (C : ℝ) (M : ℕ)
    (h : HasEdgeBounds k C M) (hk : Measurable k) (t : ℝ) : FrequencyWeight d R where
  symbol := fun ξ => k (shellX d t ξ)
  measurable := hk.comp (continuous_shellX d t).measurable
  bound := (shellProfileSymbol (d := d) k C M h hk t).bound
  abs_le ξ _ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, shellProfileSymbol] using
      (shellProfileSymbol (d := d) k C M h hk t).norm_le ξ

theorem shellProfileWeight_operator (R : ℝ≥0) {k : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds k C M) (hk : Measurable k) (t : ℝ) :
    (shellProfileWeight (d := d) R k C M h hk t).operator =
      coefficientSymbolMultiplier R (shellProfileSymbol k C M h hk t) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  exact ((shellProfileWeight R k C M h hk t).operator_coeFn f).trans
    (coefficientSymbolMultiplier_coeFn R (shellProfileSymbol k C M h hk t) f).symm

theorem weightedShellDoubleCommutator_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) (f : FreeL2 d) :
    weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t f =ᵐ[volume]
      fun ξ => ∫ η, (k (shellX d t ξ) : ℂ) *
        (momentumLength (η - ξ) ^ 2 : ℂ) *
          positionKernel Ω ξ η * (k (shellX d t η) : ℂ) * f η := by
  let s := shellProfileSymbol (d := d) k C 0 h hk t
  let r := shellDoubleCommutatorRow Ω hfinite t
  let a := multiplierSandwichRow s s r
  have ha : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ)
      ((k (shellX d t ξ) : ℂ) * (momentumLength (η - ξ) ^ 2 : ℂ) *
        positionKernel Ω ξ η * (k (shellX d t η) : ℂ)) := by
    intro ξ
    apply (multiplierSandwichRow_coeFn s s r _ (shellDoubleCommutatorRow_coeFn
      Ω hfinite t) ξ).trans
    exact Filter.Eventually.of_forall fun η => by
      dsimp only
      change (starRingEnd ℂ) ((k (shellX d t ξ) : ℂ) *
        shellDoubleCommutatorKernel Ω t ξ η * (k (shellX d t η) : ℂ)) = _
      by_cases hξ : 0 < shellX d t ξ
      · by_cases hη : 0 < shellX d t η
        · rw [shellDoubleCommutatorKernel_of_pos Ω t ξ η hξ hη]
          congr 1
          ring
        · simp only [h.zero _ (le_of_not_gt hη), Complex.ofReal_zero, mul_zero]
      · simp only [h.zero _ (le_of_not_gt hξ), Complex.ofReal_zero, zero_mul]
  exact rows_integralKernel _ a _
    (multiplierSandwich_rows s s _ r (shellDoubleCommutator_rows Ω hfinite t)) ha f

theorem momentumLength_sub_sq (ξ η : Point d) :
    momentumLength (η - ξ) ^ 2 = (2 * Real.pi) ^ 2 * ‖ξ - η‖ ^ 2 := by
  rw [momentumLength, mul_pow, norm_sub_rev]

theorem frequencyCompression_weightedShellDoubleCommutator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    frequencyCompression R
      (weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t) =
        (shellProfileWeight R k C 0 h hk t).operator *
          FrozenTrial.doubleCommutator (FrozenTrial.gram (coefficientRestriction Ω R))
            (momentum R) * (shellProfileWeight R k C 0 h hk t).operator := by
  let s := shellProfileSymbol (d := d) k C 0 h hk t
  let w := shellProfileWeight (d := d) R k C 0 h hk t
  let A := weightedShellDoubleCommutator Ω s t
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [frequencyProjection_coeFn R (A f.val),
    weightedShellDoubleCommutator_kernel Ω hfinite h hk t f.val,
    weightedDoubleCommutator_kernel Ω hfinite R w f] with ξ hp ha hw
  change (frequencyProjection R (A f.val)).val ξ =
    ((w.operator * FrozenTrial.doubleCommutator
      (FrozenTrial.gram (coefficientRestriction Ω R)) (momentum R) * w.operator) f).val ξ
  rw [hp, hw]
  by_cases hξ : ξ ∈ Metric.closedBall 0 (R : ℝ)
  · rw [indicator_of_mem hξ, indicator_of_mem hξ]
    change A f.val ξ = (k (shellX d t ξ) : ℂ) * _
    change A f.val ξ = _ at ha
    rw [ha]
    change (∫ η, (k (shellX d t ξ) : ℂ) * (momentumLength (η - ξ) ^ 2 : ℂ) *
      positionKernel Ω ξ η * (k (shellX d t η) : ℂ) * f.val η) =
        (k (shellX d t ξ) : ℂ) * ∫ η,
          (((2 * Real.pi) ^ 2 * ‖ξ - η‖ ^ 2 : ℝ) : ℂ) *
            positionKernel Ω ξ η * (k (shellX d t η) : ℂ) * f.val η
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun η => by
      dsimp only
      rw [← Complex.ofReal_pow, momentumLength_sub_sq]
      ring
  · rw [indicator_of_notMem hξ, indicator_of_notMem hξ]

theorem coefficientWeightedDoubleCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (R : ℝ≥0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq ((shellProfileWeight R k C 0 h hk t).operator *
      FrozenTrial.doubleCommutator (FrozenTrial.gram (coefficientRestriction Ω R))
        (momentum R) * (shellProfileWeight R k C 0 h hk t).operator) ≤
      ENNReal.ofReal (midpointConstant 2 * Real.exp 1 * midpointHeatConstant 2 *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4)) := by
  rw [← frequencyCompression_weightedShellDoubleCommutator Ω hfinite R h hk t]
  exact (frequencyCompression_hilbertSchmidtSq_le R _).trans
    (weightedShellDoubleCommutator_heat_le Ω hfinite hpos h hk hroot hd ht ht1)

theorem coefficientRootDoubleCommutator_difference_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (R : ℝ≥0) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {a : ℝ} (ha : 0 < a) :
    hilbertSchmidtSq (frequencyCompression R (regularizedRootDoubleCommutator Ω a ha t) -
      frequencyCompression R (sharpRootDoubleCommutator Ω t)) ≤
        ENNReal.ofReal (2 * a * (midpointConstant 1 * Real.exp 1 * midpointHeatConstant 2) *
          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4)) := by
  rw [← frequencyCompression_sub]
  exact (frequencyCompression_hilbertSchmidtSq_le R _).trans
    (rootDoubleCommutator_difference_heat_le Ω hfinite hpos hd ht ht1 ha)

theorem coefficientRootDoubleCommutator_difference_uniform_convergence :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (R : ℝ≥0) (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          hilbertSchmidtSq (frequencyCompression R
              (regularizedRootDoubleCommutator Ω a ha t) -
            frequencyCompression R (sharpRootDoubleCommutator Ω t)) ≤
              ENNReal.ofReal (ε * domainVolume (Ω : Set (Point d)) *
                weyl d 1 ((d : ℝ) / 2) * normalizedHeatLoss Ω hfinite (1 / 4)) := by
  intro ε hε
  obtain ⟨δ, hδ, hconv⟩ := rootDoubleCommutator_difference_uniform_convergence ε hε
  refine ⟨δ, hδ, ?_⟩
  intro d hd Ω hfinite hpos R t ht ht1 a ha haδ
  rw [← frequencyCompression_sub]
  exact (frequencyCompression_hilbertSchmidtSq_le R _).trans
    (hconv d hd Ω hfinite hpos t ht ht1 a ha haδ)

end HighDimensionalNeumannPolya
