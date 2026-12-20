module

public import HighDimensionalNeumannPolya.FrozenSourceOperators
public import HighDimensionalNeumannPolya.Weyl

/-!
The exact classical counting set, including the central penalty. A
quantitative large-energy condition is proved sufficient; no domain
parameter appears in it.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

theorem norm_translation_le (ε : ℝ≥0) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    ‖r‖ ≤ 2 * ε := by
  have hsum : (∑ i : Fin d, EuclideanSpace.single i (r i)) = r := by
    ext j
    simp
  calc
    ‖r‖ = ‖∑ i : Fin d, EuclideanSpace.single i (r i)‖ := congrArg norm hsum.symm
    _ ≤ ∑ i : Fin d, ‖EuclideanSpace.single i (r i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, |r i| := by simp only [PiLp.norm_single, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, ε * decayWeight i.val := Finset.sum_le_sum fun i _ => hr i
    _ = ε * ∑ i : Fin d, decayWeight i.val := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * 2 := mul_le_mul_of_nonneg_left (sum_decayWeight_le_two d) ε.coe_nonneg
    _ = _ := mul_comm _ _

theorem norm_add_sq_le (u v : Point d) :
    ‖u + v‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real]
  nlinarith only [real_inner_le_norm u v, sq_nonneg (‖u‖ - 2 * ‖v‖)]

theorem central_classical_gap (ε : ℝ≥0) {p t a : ℝ} (r ξ : Point d)
    (hp : 8 ≤ p) (hpr : 64 * ‖r‖ ^ 2 ≤ p) (ha : 0 < a) (hat : a ≤ t)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (hξ : ‖physicalMomentum ξ‖ ^ 2 ≤ p / 2) :
    ‖physicalMomentum ξ + r‖ ^ 2 < p ∧
      (frozenDSymbol ε t r ξ) ^ 2 + 2 <
        FrozenTrial.cutoffM a (frozenXSymbol ε p t ξ) := by
  let x := frozenXSymbol ε p t ξ
  let D := frozenDSymbol ε t r ξ
  have hD : a ≤ D := hat.trans (frozenDSymbol_ge ε t r ξ hr)
  have hDpos : 0 < D := ha.trans_le hD
  have hnorm := norm_add_sq_le (physicalMomentum ξ) r
  have hgap : p / 8 ≤ x - D := by
    rw [frozenXSymbol_sub_D]
    nlinarith only [hnorm, hξ, hpr]
  have hx : p / 2 ≤ x := by
    dsimp only [x, frozenXSymbol]
    linarith only [hξ, regularization_nonneg ε ξ, ha, hat]
  have hxa : a ≤ x := by linarith only [hgap, hp, hD]
  have hm : FrozenTrial.cutoffM a x = x ^ 2 := FrozenTrial.cutoffM_eq_sq ha hxa
  have hmul : (p / 8) * (p / 2) ≤ (x - D) * (x + D) :=
    mul_le_mul hgap (by linarith only [hx, hDpos])
      (by linarith only [hp]) (by linarith only [hgap, hp])
  constructor
  · rw [frozenXSymbol_sub_D] at hgap
    linarith only [hgap, hp]
  · change D ^ 2 + 2 < FrozenTrial.cutoffM a x
    rw [hm]
    nlinarith only [hmul, hp]

theorem classical_counting_iff (ε : ℝ≥0) {p t a l : ℝ} (r ξ : Point d)
    (hp : 8 ≤ p) (hpr : 64 * ‖r‖ ^ 2 ≤ p) (ha : 0 < a) (hat : a ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    (frozenDSymbol ε t r ξ) ^ 2 +
        l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p) <
      FrozenTrial.cutoffM a (frozenXSymbol ε p t ξ) ↔
        ‖physicalMomentum ξ + r‖ ^ 2 < p := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  by_cases hξ : ‖physicalMomentum ξ‖ ^ 2 ≤ p / 2
  · have hg := central_classical_gap ε r ξ hp hpr ha hat hr hξ
    have hpen : l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p) ≤ 2 :=
      (mul_le_mul_of_nonneg_left (FrozenTrial.centralCutoff_le_one _) hl).trans
        (by simpa only [mul_one] using hl2)
    exact iff_of_true (lt_of_le_of_lt (add_le_add le_rfl hpen) hg.2) hg.1
  · have hzero : FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p) = 0 :=
      FrozenTrial.centralCutoff_eq_zero ((le_div_iff₀ hp0).mpr (by linarith only [hξ]))
    rw [hzero, mul_zero, add_zero,
      FrozenTrial.cutoffM_strict_iff ha (hat.trans (frozenDSymbol_ge ε t r ξ hr))]
    have he := frozenXSymbol_sub_D ε p t r ξ
    constructor <;> intro h <;> linarith only [he, h]

theorem classical_counting_iff_uniform (ε : ℝ≥0) {p t a l : ℝ} (r ξ : Point d)
    (hp : 8 ≤ p) (hpε : 256 * (ε : ℝ) ^ 2 ≤ p) (ha : 0 < a) (hat : a ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    (frozenDSymbol ε t r ξ) ^ 2 +
        l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p) <
      FrozenTrial.cutoffM a (frozenXSymbol ε p t ξ) ↔
        ‖physicalMomentum ξ + r‖ ^ 2 < p := by
  have hnorm := norm_translation_le ε r hr
  have hpr : 64 * ‖r‖ ^ 2 ≤ p := by
    nlinarith only [hnorm, hpε, norm_nonneg r, ε.coe_nonneg]
  exact classical_counting_iff ε r ξ hp hpr ha hat hl hl2 hr

def classicalBallCenter (r : Point d) : Point d := -(2 * Real.pi)⁻¹ • r

def classicalBallRadius (p : ℝ) : ℝ := Real.sqrt (p / (4 * Real.pi ^ 2))

theorem physicalMomentum_add_eq (r ξ : Point d) :
    physicalMomentum ξ + r = (2 * Real.pi) • (ξ - classicalBallCenter r) := by
  rw [physicalMomentum, classicalBallCenter, smul_sub, smul_smul,
    mul_neg, mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
    neg_one_smul, sub_neg_eq_add]

theorem classicalBall_iff {p : ℝ} (hp : 0 < p) (r ξ : Point d) :
    ‖physicalMomentum ξ + r‖ ^ 2 < p ↔
      ξ ∈ Metric.ball (classicalBallCenter r) (classicalBallRadius p) := by
  rw [Metric.mem_ball, dist_eq_norm, physicalMomentum_add_eq, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_pow]
  have hs : classicalBallRadius p ^ 2 = p / (4 * Real.pi ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hr : 0 < classicalBallRadius p := Real.sqrt_pos.mpr (by positivity)
  have he : (2 * Real.pi) ^ 2 * classicalBallRadius p ^ 2 = p := by
    rw [hs]
    field_simp
    ring
  have hc : 0 < (2 * Real.pi) ^ 2 := by positivity
  have hi : (2 * Real.pi) ^ 2 * ‖ξ - classicalBallCenter r‖ ^ 2 < p ↔
      ‖ξ - classicalBallCenter r‖ ^ 2 < classicalBallRadius p ^ 2 := by
    constructor
    · intro h
      exact (mul_lt_mul_iff_of_pos_left hc).mp (h.trans_eq he.symm)
    · intro h
      exact ((mul_lt_mul_iff_of_pos_left hc).mpr h).trans_eq he
  exact hi.trans (sq_lt_sq₀ (norm_nonneg _) hr.le)

theorem classical_counting_set (ε : ℝ≥0) {p t a l : ℝ} (r : Point d)
    (hp : 8 ≤ p) (hpε : 256 * (ε : ℝ) ^ 2 ≤ p) (ha : 0 < a) (hat : a ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    {ξ : Point d | (frozenDSymbol ε t r ξ) ^ 2 +
      l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p) <
        FrozenTrial.cutoffM a (frozenXSymbol ε p t ξ)} =
      Metric.ball (classicalBallCenter r) (classicalBallRadius p) := by
  ext ξ
  exact (classical_counting_iff_uniform ε r ξ hp hpε ha hat hl hl2 hr).trans
    (classicalBall_iff (lt_of_lt_of_le (by norm_num) hp) r ξ)

theorem volume_classicalBall (hd : 0 < d) {p : ℝ} (hp : 0 < p) (r : Point d) :
    volume.real (Metric.ball (classicalBallCenter r) (classicalBallRadius p)) =
      omega d * (p / (4 * Real.pi ^ 2)) ^ ((d : ℝ) / 2) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hrad : 0 ≤ classicalBallRadius p := Real.sqrt_nonneg _
  have hΓ : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hrpow : classicalBallRadius p ^ d =
      (p / (4 * Real.pi ^ 2)) ^ ((d : ℝ) / 2) := by
    rw [classicalBallRadius, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : 0 ≤ p / (4 * Real.pi ^ 2))]
    congr 1
    ring
  change (volume (Metric.ball (classicalBallCenter r) (classicalBallRadius p))).toReal = _
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hrad, ENNReal.toReal_ofReal (by positivity :
      0 ≤ Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))]
  rw [hrpow, omega_eq_gamma hd]
  ring

theorem classical_volume_eq_weyl (hd : 0 < d) (ε : ℝ≥0) {p t a l : ℝ}
    (r : Point d) (V : ℝ) (hp : 8 ≤ p) (hpε : 256 * (ε : ℝ) ^ 2 ≤ p)
    (ha : 0 < a) (hat : a ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    V * volume.real {ξ : Point d | (frozenDSymbol ε t r ξ) ^ 2 +
        l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p) <
      FrozenTrial.cutoffM a (frozenXSymbol ε p t ξ)} = weyl d V p := by
  rw [classical_counting_set ε r hp hpε ha hat hl hl2 hr,
    volume_classicalBall hd (lt_of_lt_of_le (by norm_num) hp) r, weyl]
  ring

theorem classical_set_subset_frequencyBall (ε : ℝ≥0) {p t a l : ℝ}
    (r : Point d) (ha : 0 < a) (hl : 0 ≤ l) :
    {ξ : Point d | (frozenDSymbol ε t r ξ) ^ 2 +
        l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p) <
      FrozenTrial.cutoffM a (frozenXSymbol ε p t ξ)} ⊆
        Metric.closedBall 0 (frozenFrequencyRadius ε p t : ℝ) := by
  intro ξ hξ
  by_contra hn
  have hout : (frozenFrequencyRadius ε p t : ℝ) < ‖ξ‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
  have hz := frozenCutoff_zero_outside ε p t ha ξ hout
  change (frozenDSymbol ε t r ξ) ^ 2 +
    l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p) <
      FrozenTrial.cutoffM a (frozenXSymbol ε p t ξ) at hξ
  simp only [FrozenTrial.cutoffM, FrozenTrial.cutoffH, hz,
    zero_pow (by decide : 2 ≠ 0), mul_zero, sub_self] at hξ
  exact (not_lt_of_ge (add_nonneg (sq_nonneg _)
    (mul_nonneg hl (FrozenTrial.centralCutoff_nonneg _)))) hξ

end HighDimensionalNeumannPolya.ComplexNeumann
