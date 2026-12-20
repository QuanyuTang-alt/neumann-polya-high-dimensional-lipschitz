module

public import HighDimensionalNeumannPolya.LinearTraceFactors

/-!
Actual bounded test multipliers of the shell numerator. Their position
commutators obey the pointwise Lipschitz estimate on the genuine kernel.
The cross-channel linear trace consequently has a relative heat bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def shellTestSymbol (g : ℝ → ℂ) (hg : Measurable g) (b : ℝ≥0)
    (hgb : ∀ x, ‖g x‖ ≤ b) {k : ℝ → ℝ} {C : ℝ}
    (_h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    BoundedSymbol (Point d) where
  symbol ξ := g (edgeProfile k .numerator (shellX d t ξ))
  measurable := hg.comp
    ((by unfold edgeProfile; fun_prop : Measurable (edgeProfile k .numerator)).comp
      (continuous_shellX d t).measurable)
  bound := b
  norm_le ξ := hgb _

theorem positionCommutator_hilbertSchmidtSq_le_of_symbol_difference
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (m n : BoundedSymbol (Point d)) {L : ℝ} (_hL : 0 ≤ L)
    (h : ∀ ξ η, ‖m.symbol ξ - m.symbol η‖ ≤ L * ‖n.symbol ξ - n.symbol η‖) :
    hilbertSchmidtSq (positionCommutator Ω m) ≤
      ENNReal.ofReal (L ^ 2) * hilbertSchmidtSq (positionCommutator Ω n) := by
  rw [positionCommutator_hilbertSchmidtSq_eq Ω hfinite m,
    positionCommutator_hilbertSchmidtSq_eq Ω hfinite n,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ξ
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro η
  dsimp only
  rw [← ENNReal.ofReal_mul (sq_nonneg L)]
  apply ENNReal.ofReal_le_ofReal
  simp only [norm_mul, mul_pow]
  have hb := pow_le_pow_left₀ (norm_nonneg _) (h ξ η) 2
  rw [mul_pow] at hb
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq (by ring)

theorem shellTestSymbol_commutator_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    hilbertSchmidtSq (positionCommutator Ω (shellTestSymbol g hg b hgb h hk t)) ≤
      ENNReal.ofReal (L ^ 2) * hilbertSchmidtSq (shellNumeratorCommutator Ω h hk t) := by
  apply positionCommutator_hilbertSchmidtSq_le_of_symbol_difference Ω hfinite
    _ (shellProfileSymbol (edgeProfile k .numerator) (edgeProfileConstant C .numerator)
      (edgeProfileDegree .numerator) (h.profiles .numerator)
      (by unfold edgeProfile; fun_prop) t) hL
  intro ξ η
  simpa only [shellTestSymbol, shellProfileSymbol, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] using
    hLip (edgeProfile k .numerator (shellX d t ξ))
      (edgeProfile k .numerator (shellX d t η))

theorem shellTestSymbol_commutator_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq (positionCommutator Ω (shellTestSymbol g hg b hgb h hk t)) ≤
      ENNReal.ofReal (L ^ 2 * shellNumeratorCommutatorHeatConstant C *
        relativeHeatMass Ω hfinite) := by
  apply (shellTestSymbol_commutator_le Ω hfinite hg b hgb hL hLip h hk t).trans
  have he := mul_le_mul_right
    (shellNumeratorCommutator_heat_le Ω hfinite hpos h hk hd ht ht1)
    (ENNReal.ofReal (L ^ 2))
  rw [← ENNReal.ofReal_mul (sq_nonneg L)] at he
  exact he.trans_eq (congrArg ENNReal.ofReal (by ring))

def shellCrossLinearTerm (Ω : Opens (Point d))
    (g : ℝ → ℂ) (hg : Measurable g) (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  crossChannelProduct (positionProjection Ω)
    ((shellTestSymbol g hg b hgb h hk t).operator volume)
    (edgeShellMultiplier h hk t .numerator)

theorem norm_positionProjection_le (Ω : Opens (Point d)) :
    ‖positionProjection Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (by simpa only [one_mul] using norm_positionProjection_apply_le Ω)

theorem shellCrossLinearTerm_isTraceClass
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (shellCrossLinearTerm Ω g hg b hgb h hk t) :=
  crossChannelProduct_isTraceClass (positionProjection_idempotent Ω)
    ((shellTestSymbol_commutator_heat_le Ω hfinite hpos hd hg b hgb hL hLip h hk
      ht ht1).trans_lt ENNReal.ofReal_lt_top)
    ((shellNumeratorCommutator_heat_le Ω hfinite hpos h hk hd ht ht1).trans_lt
      ENNReal.ofReal_lt_top)

theorem shellCrossLinearTerm_trace_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖operatorTrace (shellCrossLinearTerm Ω g hg b hgb h hk t)‖ ≤
      L * shellNumeratorCommutatorHeatConstant C * relativeHeatMass Ω hfinite := by
  let A := positionCommutator Ω (shellTestSymbol g hg b hgb h hk t)
  let M := shellNumeratorCommutator Ω h hk t
  let B := relativeHeatMass Ω hfinite
  let K := shellNumeratorCommutatorHeatConstant C
  have hB : 0 ≤ B := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hK : 0 ≤ K := shellNumeratorCommutatorHeatConstant_nonneg C
  have hbM := shellNumeratorCommutator_heat_le Ω hfinite hpos h hk hd ht ht1
  have hbA := shellTestSymbol_commutator_heat_le Ω hfinite hpos hd hg b hgb hL hLip
    h hk ht ht1
  have hrM : hilbertSchmidtNorm M ^ 2 ≤ K * B :=
    hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg hK hB) hbM
  have hrA : hilbertSchmidtNorm A ^ 2 ≤ (L ^ 2 * K) * B :=
    hilbertSchmidtNorm_sq_le_of_bound (by positivity) hbA
  have hAM := hilbertSchmidtNorm_le_sqrt_product (by positivity : 0 ≤ L ^ 2 * K) hrA
  have hMM := hilbertSchmidtNorm_le_sqrt_product hK hrM
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL] at hAM
  apply (crossChannelProduct_trace_norm_le (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (hbA.trans_lt ENNReal.ofReal_lt_top)
    (hbM.trans_lt ENNReal.ofReal_lt_top)).trans
  change hilbertSchmidtNorm A * hilbertSchmidtNorm M ≤ L * K * B
  calc
    _ ≤ (L * Real.sqrt K * Real.sqrt B) * (Real.sqrt K * Real.sqrt B) :=
      mul_le_mul hAM hMM (hilbertSchmidtNorm_nonneg _) (by positivity)
    _ = _ := by ring_nf; rw [Real.sq_sqrt hK, Real.sq_sqrt hB]

end HighDimensionalNeumannPolya
