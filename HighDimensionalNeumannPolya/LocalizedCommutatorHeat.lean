module

public import HighDimensionalNeumannPolya.ActualSmoothTraceExpansion
public import HighDimensionalNeumannPolya.WeightedCommutatorFactors

/-!
Localized position commutators retain polynomial endpoint weights.
The actual shell test multiplier gains an inverse energy factor when
the scalar test vanishes below a positive energy.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem localizedShellCommutator_hilbertSchmidtSq_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {f : ℝ → ℝ} {C : ℝ} {M : ℕ} (h : HasEdgeBounds f C M) (hf : Measurable f)
    (l : BoundedSymbol (Point d)) (D : ℝ) (N : ℕ) (t : ℝ)
    (hl : ∀ ξ η : Point d, ‖l.symbol ξ‖ ^ 2 ≤
      D ^ 2 * (1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ (2 * N)) :
    hilbertSchmidtSq (l.operator volume *
      positionCommutator Ω (shellProfileSymbol f C M h hf t)) ≤
        ENNReal.ofReal (D ^ 2) * weightedPositionKernelSq Ω f N t := by
  have he := shellOutsideCommutator_hilbertSchmidtSq_le Ω hfinite h hf l unitSymbol
    (D ^ 2) N t (fun ξ η => by
      simpa only [unitSymbol, norm_one, one_pow, mul_one] using hl ξ η)
  change hilbertSchmidtSq ((l.operator volume).comp
    (positionCommutator Ω (shellProfileSymbol f C M h hf t))) ≤ _
  simpa only [unitSymbol_operator, ContinuousLinearMap.comp_id] using he

theorem localizedShellCommutator_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {f : ℝ → ℝ} {C : ℝ} {M : ℕ} (h : HasEdgeBounds f C M) (hf : Measurable f)
    (l : BoundedSymbol (Point d)) (D : ℝ) (N : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : ∀ ξ η : Point d, ‖l.symbol ξ‖ ^ 2 ≤
      D ^ 2 * (1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ (2 * N)) :
    hilbertSchmidtSq (l.operator volume *
      positionCommutator Ω (shellProfileSymbol f C M h hf t)) ≤
        ENNReal.ofReal (D ^ 2 * weightedEdgeHeatConstant C M N * Real.exp 1 *
          relativeHeatMass Ω hfinite) := by
  apply (localizedShellCommutator_hilbertSchmidtSq_le Ω hfinite h hf l D N t hl).trans
  have he := mul_le_mul_right
    (weightedPositionKernelSq_heat_le Ω hfinite hpos h hf hd ht ht1 N)
      (ENNReal.ofReal (D ^ 2))
  rw [← ENNReal.ofReal_mul (sq_nonneg D)] at he
  exact he.trans_eq (congrArg ENNReal.ofReal (by unfold relativeHeatMass; ring))

theorem edgeProfile_numerator_le_positive_sq
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (x : ℝ) :
    edgeProfile k .numerator x ≤ max x 0 ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    unfold edgeProfile
    nlinarith only [sq_nonneg (x - k x ^ 2)]
  · rw [max_eq_right (le_of_not_ge hx), (h.profiles .numerator).zero x (le_of_not_ge hx)]
    norm_num

theorem shellTestSymbol_highTail_norm_le
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {T : ℝ} (hT : 0 < T) (hzero : ∀ y, y < T → g y = 0)
    (t : ℝ) (ξ η : Point d) :
    ‖(shellTestSymbol g hg b hb h hk t).symbol ξ‖ ≤
      ((b : ℝ) / T) * (1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ 2 := by
  let x := shellX d t ξ
  let w := 1 + max x 0 + max (shellX d t η) 0
  change ‖g (edgeProfile k .numerator x)‖ ≤ ((b : ℝ) / T) * w ^ 2
  by_cases hx : edgeProfile k .numerator x < T
  · rw [hzero _ hx, norm_zero]
    positivity
  · have hTw : T ≤ w ^ 2 :=
      (le_of_not_gt hx).trans ((edgeProfile_numerator_le_positive_sq h x).trans
        (pow_le_pow_left₀ (le_max_right _ _) (by
          dsimp only [w]; linarith only [le_max_right (shellX d t η) 0]) 2))
    apply (hb _).trans
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hT).mpr
    exact mul_le_mul_of_nonneg_left hTw b.coe_nonneg

theorem shellTestSymbol_localizedCommutator_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k f : ℝ → ℝ} {C D : ℝ} {M : ℕ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hf : HasEdgeBounds f D M) (hfm : Measurable f)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq ((shellTestSymbol g hg b hb h hk t).operator volume *
      positionCommutator Ω (shellProfileSymbol f D M hf hfm t)) ≤
        ENNReal.ofReal ((b : ℝ) ^ 2 * weightedEdgeHeatConstant D M 0 * Real.exp 1 *
          relativeHeatMass Ω hfinite) := by
  apply localizedShellCommutator_heat_le Ω hfinite hpos hd hf hfm _ b 0 ht ht1
  intro ξ η
  simpa only [shellTestSymbol, Nat.mul_zero, pow_zero, mul_one] using
    pow_le_pow_left₀ (norm_nonneg _) (hb _) 2

theorem shellTestSymbol_localizedCommutator_highTail_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k f : ℝ → ℝ} {C D : ℝ} {M : ℕ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hf : HasEdgeBounds f D M) (hfm : Measurable f)
    {T : ℝ} (hT : 0 < T) (hzero : ∀ y, y < T → g y = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq ((shellTestSymbol g hg b hb h hk t).operator volume *
      positionCommutator Ω (shellProfileSymbol f D M hf hfm t)) ≤
        ENNReal.ofReal (((b : ℝ) / T) ^ 2 * weightedEdgeHeatConstant D M 2 * Real.exp 1 *
          relativeHeatMass Ω hfinite) := by
  apply localizedShellCommutator_heat_le Ω hfinite hpos hd hf hfm _ (b / T) 2 ht ht1
  intro ξ η
  have he := pow_le_pow_left₀ (norm_nonneg _)
    (shellTestSymbol_highTail_norm_le hg b hb h hk hT hzero t ξ η) 2
  simpa only [mul_pow, ← pow_mul] using he

end HighDimensionalNeumannPolya
