module

public import HighDimensionalNeumannPolya.InsideLinearFactors

/-!
Relative heat estimates for the actual first two inside products and
the third product with its outside root. All right-factor bounds come
from genuine position commutator kernels.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def shellInsideLinearProduct (Ω : Opens (Point d))
    (g : ℝ → ℂ) (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k f q : ℝ → ℝ} {C D A : ℝ} {M N : ℕ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hf : HasEdgeBounds f D M) (hfm : Measurable f)
    (hq : HasEdgeBounds q A N) (hqm : Measurable q) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  insideLinearProduct (positionProjection Ω)
    ((shellTestSymbol g hg b hb h hk t).operator volume)
    (shellProfileMultiplier f D M hf hfm t) (shellProfileMultiplier q A N hq hqm t) 1

theorem shellInsideLinearProduct_heat_of_localization
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k f q : ℝ → ℝ} {C D A : ℝ} {M N : ℕ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hf : HasEdgeBounds f D M) (hfm : Measurable f)
    (hq : HasEdgeBounds q A N) (hqm : Measurable q)
    {S : ℝ} (hS : 0 ≤ S) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hloc : ∀ ξ η : Point d, ‖(shellTestSymbol g hg b hb h hk t).symbol ξ‖ ^ 2 ≤
      S ^ 2 * (1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ (2 * n)) :
    IsTraceClass (shellInsideLinearProduct Ω g hg b hb h hk hf hfm hq hqm t) ∧
    ‖operatorTrace (shellInsideLinearProduct Ω g hg b hb h hk hf hfm hq hqm t)‖ ≤
      S * Real.sqrt (weightedEdgeHeatConstant D M n * Real.exp 1) *
        Real.sqrt (weightedEdgeHeatConstant A N 0 * Real.exp 1) *
          relativeHeatMass Ω hfinite := by
  have hl := localizedShellCommutator_heat_le Ω hfinite hpos hd hf hfm
    (shellTestSymbol g hg b hb h hk t) S n ht ht1 hloc
  have hr := shellCommutator_hilbertSchmidtSq_heat_le Ω hfinite hpos hq hqm hd ht ht1
  have he : (weightedEdgeHeatConstant A N 0 * Real.exp 1) * relativeHeatMass Ω hfinite =
      weightedEdgeHeatConstant A N 0 * Real.exp 1 *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4) := by unfold relativeHeatMass; ring
  apply insideLinearProduct_trace_heat_of_sq_le Ω hfinite hpos hd _ _ _ 1
    (mul_nonneg (weightedEdgeHeatConstant_nonneg D M n) (Real.exp_pos _).le)
    (mul_nonneg (weightedEdgeHeatConstant_nonneg A N 0) (Real.exp_pos _).le) hS
  · simpa only [positionCommutator, ← ContinuousLinearMap.mul_def,
      shellProfileMultiplier, mul_assoc] using hl
  · simpa only [mul_one, he, positionCommutator, ← ContinuousLinearMap.mul_def,
      shellProfileMultiplier] using hr

theorem shellInsideLinearProduct_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k f q : ℝ → ℝ} {C D A : ℝ} {M N : ℕ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hf : HasEdgeBounds f D M) (hfm : Measurable f)
    (hq : HasEdgeBounds q A N) (hqm : Measurable q)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (shellInsideLinearProduct Ω g hg b hb h hk hf hfm hq hqm t) ∧
    ‖operatorTrace (shellInsideLinearProduct Ω g hg b hb h hk hf hfm hq hqm t)‖ ≤
      b * Real.sqrt (weightedEdgeHeatConstant D M 0 * Real.exp 1) *
        Real.sqrt (weightedEdgeHeatConstant A N 0 * Real.exp 1) *
          relativeHeatMass Ω hfinite := by
  apply shellInsideLinearProduct_heat_of_localization Ω hfinite hpos hd hg b hb h hk
    hf hfm hq hqm b.coe_nonneg 0 ht ht1
  intro ξ η
  simpa only [shellTestSymbol, Nat.mul_zero, pow_zero, mul_one] using
    pow_le_pow_left₀ (norm_nonneg _) (hb _) 2

theorem shellInsideLinearProduct_highTail_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k f q : ℝ → ℝ} {C D A : ℝ} {M N : ℕ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hf : HasEdgeBounds f D M) (hfm : Measurable f)
    (hq : HasEdgeBounds q A N) (hqm : Measurable q)
    {T : ℝ} (hT : 0 < T) (hzero : ∀ y, y < T → g y = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (shellInsideLinearProduct Ω g hg b hb h hk hf hfm hq hqm t) ∧
    ‖operatorTrace (shellInsideLinearProduct Ω g hg b hb h hk hf hfm hq hqm t)‖ ≤
      ((b : ℝ) / T) * Real.sqrt (weightedEdgeHeatConstant D M 2 * Real.exp 1) *
        Real.sqrt (weightedEdgeHeatConstant A N 0 * Real.exp 1) *
          relativeHeatMass Ω hfinite := by
  apply shellInsideLinearProduct_heat_of_localization Ω hfinite hpos hd hg b hb h hk
    hf hfm hq hqm (div_nonneg b.coe_nonneg hT.le) 2 ht ht1
  intro ξ η
  simpa only [mul_pow, ← pow_mul] using
    pow_le_pow_left₀ (norm_nonneg _)
      (shellTestSymbol_highTail_norm_le hg b hb h hk hT hzero t ξ η) 2

def shellInsideRootProduct (Ω : Opens (Point d))
    (g : ℝ → ℂ) (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  insideLinearProduct (positionProjection Ω)
    ((shellTestSymbol g hg b hb h hk t).operator volume)
    (edgeShellMultiplier h hk t .root) (edgeShellMultiplier h hk t .square)
    (edgeShellMultiplier h hk t .root * positionProjection Ω)

theorem shellInsideRootProduct_heat_of_localization
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {S : ℝ} (hS : 0 ≤ S) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hloc : ∀ ξ η : Point d, ‖(shellTestSymbol g hg b hb h hk t).symbol ξ‖ ^ 2 ≤
      S ^ 2 * (1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ (2 * n)) :
    IsTraceClass (shellInsideRootProduct Ω g hg b hb h hk t) ∧
    ‖operatorTrace (shellInsideRootProduct Ω g hg b hb h hk t)‖ ≤
      S * Real.sqrt (weightedEdgeHeatConstant C 0 n * Real.exp 1) *
        Real.sqrt (C ^ 2 * weightedEdgeHeatConstant (edgeProfileConstant C .square) 1 1 *
          Real.exp 1) * relativeHeatMass Ω hfinite := by
  have hl := localizedShellCommutator_heat_le Ω hfinite hpos hd h hk
    (shellTestSymbol g hg b hb h hk t) S n ht ht1 hloc
  have hr := shellRightFactorCommutator_heat_le Ω hfinite hpos (h.profiles .square) h
    (by unfold edgeProfile; fun_prop) hk hd ht ht1
  have hcontract := hilbertSchmidtSq_comp_contraction_right
    ((positionCommutator Ω (shellProfileSymbol (edgeProfile k .square)
      (edgeProfileConstant C .square) 1 (h.profiles .square)
        (by unfold edgeProfile; fun_prop) t)) * edgeShellMultiplier h hk t .root)
    (positionProjection Ω) (norm_positionProjection_apply_le Ω)
  apply insideLinearProduct_trace_heat_of_sq_le Ω hfinite hpos hd _ _ _ _
    (mul_nonneg (weightedEdgeHeatConstant_nonneg C 0 n) (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg (sq_nonneg C) (weightedEdgeHeatConstant_nonneg _ _ _))
      (Real.exp_pos _).le) hS
  · simpa only [positionCommutator, ← ContinuousLinearMap.mul_def,
      shellProfileMultiplier, edgeShellMultiplier, edgeProfile, edgeProfileConstant,
      edgeProfileDegree, mul_assoc] using hl
  · apply (show hilbertSchmidtSq
        ((edgeShellMultiplier h hk t .square * positionProjection Ω -
          positionProjection Ω * edgeShellMultiplier h hk t .square) *
            (edgeShellMultiplier h hk t .root * positionProjection Ω)) ≤
        hilbertSchmidtSq ((positionCommutator Ω (shellProfileSymbol (edgeProfile k .square)
          (edgeProfileConstant C .square) 1 (h.profiles .square)
            (by unfold edgeProfile; fun_prop) t)).comp
              (shellProfileMultiplier k C 0 h hk t)) from by
      simpa only [positionCommutator, ← ContinuousLinearMap.mul_def, mul_assoc,
        edgeShellMultiplier, edgeProfile, edgeProfileConstant, edgeProfileDegree,
        shellProfileMultiplier] using hcontract).trans
    have he : (C ^ 2 * weightedEdgeHeatConstant (edgeProfileConstant C .square) 1 1 *
        Real.exp 1) * relativeHeatMass Ω hfinite =
        C ^ 2 * weightedEdgeHeatConstant (edgeProfileConstant C .square) 1 1 *
          Real.exp 1 * domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4) := by unfold relativeHeatMass; ring
    simpa only [he, edgeProfileDegree, Nat.zero_add] using hr

theorem shellInsideRootProduct_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (shellInsideRootProduct Ω g hg b hb h hk t) ∧
    ‖operatorTrace (shellInsideRootProduct Ω g hg b hb h hk t)‖ ≤
      b * Real.sqrt (weightedEdgeHeatConstant C 0 0 * Real.exp 1) *
        Real.sqrt (C ^ 2 * weightedEdgeHeatConstant (edgeProfileConstant C .square) 1 1 *
          Real.exp 1) * relativeHeatMass Ω hfinite := by
  apply shellInsideRootProduct_heat_of_localization Ω hfinite hpos hd hg b hb h hk
    b.coe_nonneg 0 ht ht1
  intro ξ η
  simpa only [shellTestSymbol, Nat.mul_zero, pow_zero, mul_one] using
    pow_le_pow_left₀ (norm_nonneg _) (hb _) 2

theorem shellInsideRootProduct_highTail_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {T : ℝ} (hT : 0 < T) (hzero : ∀ y, y < T → g y = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (shellInsideRootProduct Ω g hg b hb h hk t) ∧
    ‖operatorTrace (shellInsideRootProduct Ω g hg b hb h hk t)‖ ≤
      ((b : ℝ) / T) * Real.sqrt (weightedEdgeHeatConstant C 0 2 * Real.exp 1) *
        Real.sqrt (C ^ 2 * weightedEdgeHeatConstant (edgeProfileConstant C .square) 1 1 *
          Real.exp 1) * relativeHeatMass Ω hfinite := by
  apply shellInsideRootProduct_heat_of_localization Ω hfinite hpos hd hg b hb h hk
    (div_nonneg b.coe_nonneg hT.le) 2 ht ht1
  intro ξ η
  simpa only [mul_pow, ← pow_mul] using
    pow_le_pow_left₀ (norm_nonneg _)
      (shellTestSymbol_highTail_norm_le hg b hb h hk hT hzero t ξ η) 2

end HighDimensionalNeumannPolya
