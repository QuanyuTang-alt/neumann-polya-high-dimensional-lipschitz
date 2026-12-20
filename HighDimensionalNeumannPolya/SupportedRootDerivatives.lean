module

public import HighDimensionalNeumannPolya.PhysicalSymbolDerivatives
public import HighDimensionalNeumannPolya.SupportedPolynomialOverlap

/-!
The actual source square-root weight and its physical unit directional
derivatives have bounded normalized squared integrals. Support is
proved for the derivatives, and every integral is justified before the
dimension-independent polynomial moment estimate is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def frozenRootSymbol (ε : ℝ≥0) (a t : ℝ) (ξ : Point d) : ℝ :=
  FrozenTrial.cutoffRoot a (frozenXSymbol ε ((d : ℝ) / 2) t ξ)

def frozenRootDirection (ε : ℝ≥0) (a t : ℝ) (e ξ : Point d) : ℝ :=
  fderiv ℝ (fun y => FrozenTrial.cutoffRoot a
    (physicalXSymbol ε ((d : ℝ) / 2) t y)) (physicalMomentum ξ) e

theorem physicalXSymbol_physicalMomentum (ε : ℝ≥0) (p t : ℝ) (ξ : Point d) :
    physicalXSymbol ε p t (physicalMomentum ξ) = frozenXSymbol ε p t ξ := by
  rw [physicalXSymbol_eq, momentumToFrequency_physicalMomentum]

theorem endpointPolynomialBase_one_le (ε : ℝ≥0) (e ξ : Point d) :
    1 ≤ endpointPolynomialBase ε e ξ := by
  unfold endpointPolynomialBase
  linarith only [abs_nonneg (shellX d 0 ξ), regularization_nonneg ε ξ,
    abs_nonneg (⟪physicalMomentum ξ, e⟫_ℝ)]

theorem frozenXSymbol_le_endpointPolynomialBase (ε : ℝ≥0) {t T : ℝ}
    (hT : 0 ≤ T) (htT : t ≤ T) (e ξ : Point d) :
    frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ (1 + T) * endpointPolynomialBase ε e ξ := by
  have hs := le_abs_self (shellX d 0 ξ)
  have hbase := endpointPolynomialBase_one_le ε e ξ
  have hTmul := mul_le_mul_of_nonneg_left hbase hT
  unfold endpointPolynomialBase at hTmul ⊢
  unfold shellX at hs hTmul ⊢
  rw [add_zero] at hs hTmul ⊢
  unfold frozenXSymbol
  nlinarith only [hs, htT, hTmul, abs_nonneg (⟪physicalMomentum ξ, e⟫_ℝ)]

theorem frozenRootSymbol_nonneg (ε : ℝ≥0) (a t : ℝ) (ξ : Point d) :
    0 ≤ frozenRootSymbol ε a t ξ :=
  FrozenTrial.cutoffRoot_nonneg _ _

theorem frozenRootSymbol_zero {a : ℝ} (ha : 0 < a) (ε : ℝ≥0) (t : ℝ)
    (ξ : Point d) (hx : frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0) :
    frozenRootSymbol ε a t ξ = 0 :=
  FrozenTrial.cutoffRoot_zero ha (hx.le.trans (by positivity))

theorem frozenRootDirection_zero {a : ℝ} (ha : 0 < a) (ε : ℝ≥0) (t : ℝ)
    (e ξ : Point d) (hx : frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0) :
    frozenRootDirection ε a t e ξ = 0 := by
  have hx' : physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) < 0 := by
    rwa [physicalXSymbol_physicalMomentum]
  have hc : ContinuousAt (physicalXSymbol ε ((d : ℝ) / 2) t) (physicalMomentum ξ) :=
    (contDiff_physicalXSymbol ε ((d : ℝ) / 2) t (n := ⊤)).continuous.continuousAt
  have h : (fun y => FrozenTrial.cutoffRoot a (physicalXSymbol ε ((d : ℝ) / 2) t y))
      =ᶠ[𝓝 (physicalMomentum ξ)] fun _ => (0 : ℝ) := by
    filter_upwards [hc.eventually_lt_const hx'] with y hy
    exact FrozenTrial.cutoffRoot_zero ha (hy.le.trans (by positivity))
  unfold frozenRootDirection
  rw [h.fderiv_eq]
  change (fderiv ℝ (Function.const (Point d) (0 : ℝ)) (physicalMomentum ξ)) e = 0
  rw [fderiv_const]
  rfl

theorem frozenRootSymbol_sq_le (ε : ℝ≥0) {a t T : ℝ} (ha : 0 < a)
    (hT : 0 ≤ T) (htT : t ≤ T) (e ξ : Point d) :
    frozenRootSymbol ε a t ξ ^ 2 ≤
      (1 + T) ^ 2 * fullFrequencyWeight ε 2 0 t e ξ := by
  by_cases hx : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · have hk : frozenRootSymbol ε a t ξ ^ 2 ≤
        frozenXSymbol ε ((d : ℝ) / 2) t ξ := by
      exact (pow_le_pow_left₀ (frozenRootSymbol_nonneg ε a t ξ)
        (FrozenTrial.cutoffRoot_le_sqrt _ _) 2).trans_eq (Real.sq_sqrt hx)
    have hbase := endpointPolynomialBase_one_le ε e ξ
    have hX := frozenXSymbol_le_endpointPolynomialBase ε hT htT e ξ
    rw [fullFrequencyWeight_zero_on_support ε 2 t e ξ hx]
    have hcoef : 1 ≤ (1 + T) * endpointPolynomialBase ε e ξ := by
      exact (hbase.trans (le_mul_of_one_le_left (endpointPolynomialBase_nonneg ε e ξ)
        (by linarith only [hT])))
    exact (hk.trans hX).trans (by
      rw [← mul_pow]
      nlinarith only [hcoef])
  · rw [frozenRootSymbol_zero ha ε t ξ (lt_of_not_ge hx), zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (fullFrequencyWeight_nonneg ε 2 0 t e ξ)

theorem frozenRootDirection_sq_le (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (t : ℝ) (e ξ : Point d) (he : ‖e‖ = 1) :
    frozenRootDirection ε a t e ξ ^ 2 ≤
      (FrozenTrial.rootDerivativeBound a ha : ℝ) ^ 2 * (40 * ε + 2) ^ 2 *
        fullFrequencyWeight ε 2 0 t e ξ := by
  by_cases hx : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · have h := physicalCutoffRoot_direction_le ε ((d : ℝ) / 2) t ha
      (physicalMomentum ξ) e he
    change |frozenRootDirection ε a t e ξ| ≤
      FrozenTrial.rootDerivativeBound a ha * (40 * ε + 2 * |⟪physicalMomentum ξ, e⟫_ℝ|) at h
    have hb := endpointPolynomialBase_one_le ε e ξ
    have hz : |⟪physicalMomentum ξ, e⟫_ℝ| ≤ endpointPolynomialBase ε e ξ := by
      unfold endpointPolynomialBase
      linarith only [abs_nonneg (shellX d 0 ξ), regularization_nonneg ε ξ]
    have hc : 40 * ε + 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ≤
        (40 * ε + 2) * endpointPolynomialBase ε e ξ := by
      have hε := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 40 * (ε : ℝ))
      nlinarith only [hε, hz]
    have hs := pow_le_pow_left₀ (abs_nonneg _) (h.trans
      (mul_le_mul_of_nonneg_left hc (FrozenTrial.rootDerivativeBound a ha).coe_nonneg)) 2
    rw [sq_abs, mul_pow, mul_pow] at hs
    rw [fullFrequencyWeight_zero_on_support ε 2 t e ξ hx]
    exact hs.trans_eq (by ring)
  · rw [frozenRootDirection_zero ha ε t e ξ (lt_of_not_ge hx),
      zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fullFrequencyWeight_nonneg ε 2 0 t e ξ)

theorem fullFrequencyWeight_zero_le (ε : ℝ≥0) (N : ℕ) {c : ℝ}
    (hc : 0 ≤ c) (t : ℝ) (e ξ : Point d) :
    fullFrequencyWeight ε N 0 t e ξ ≤ fullFrequencyWeight ε N c t e ξ := by
  rw [fullFrequencyWeight_eq, fullFrequencyWeight_eq]
  unfold fullSupportedWeight
  split_ifs with hx
  · rw [zero_mul, Real.exp_zero, mul_one]
    apply le_mul_of_one_le_right (pow_nonneg (by
      have hg := regularization_nonneg ε ξ
      positivity) N)
    apply Real.one_le_exp_iff.mpr
    exact mul_nonneg hc (by nlinarith only [hx, sq_nonneg (regularization ε ξ)])
  · exact le_refl _

theorem continuous_frozenRootDirection (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (t : ℝ) (e : Point d) : Continuous (frozenRootDirection ε a t e) := by
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : Point d =>
      FrozenTrial.cutoffRoot a (physicalXSymbol ε ((d : ℝ) / 2) t y)) :=
    (FrozenTrial.cutoffRoot_contDiff ha).comp (contDiff_physicalXSymbol ε _ t)
  have hd : Continuous (fderiv ℝ (fun y : Point d =>
      FrozenTrial.cutoffRoot a (physicalXSymbol ε ((d : ℝ) / 2) t y))) :=
    hc.continuous_fderiv (by norm_num)
  exact (hd.comp (by unfold physicalMomentum; fun_prop)).clm_apply continuous_const

theorem normalized_fullFrequencyWeight_zero_le (hd : 4 ≤ d) (ε : ℝ≥0)
    (N : ℕ) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    (∫ ξ : Point d, fullFrequencyWeight ε N 0 t e ξ) / weyl d 1 ((d : ℝ) / 2) ≤
      fullRadialMassBound ε N (fullWeightExponent ε) (fullWeightExponent ε) T
        (fullWeightExponent ε) := by
  have hm := integral_mono (integrable_fullFrequencyWeight ε N 0 t hp e)
    (integrable_fullFrequencyWeight ε N (fullWeightExponent ε) t hp e)
    (fullFrequencyWeight_zero_le ε N (fullWeightExponent_pos ε).le t e)
  have hW : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  exact (div_le_div_of_nonneg_right hm hW.le).trans
    ((normalized_fullFrequencyWeight_le hd ε N (fullWeightExponent_pos ε)
      (fullWeightExponent_pos ε).le ht (fullWeightExponent_pos ε)
      (fullWeightExponent_decay ε) hp e he (fullWeightExponent_regularization_small ε)
      (fullWeightExponent_direction_small ε)).trans
        (fullRadialMassBound_mono ε N (fullWeightExponent_pos ε)
          (fullWeightExponent_pos ε).le ht htT (fullWeightExponent_pos ε).le))

theorem integrable_frozenRootSymbol_sq (ε : ℝ≥0) {a t T : ℝ} (ha : 0 < a)
    (hT : 0 ≤ T) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) :
    Integrable (fun ξ : Point d => frozenRootSymbol ε a t ξ ^ 2) := by
  apply ((integrable_fullFrequencyWeight ε 2 0 t hp e).const_mul ((1 + T) ^ 2)).mono'
  · exact (((FrozenTrial.cutoffRoot_continuous a).comp
      (frozenXSymbol_continuous ε ((d : ℝ) / 2) t)).pow 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact frozenRootSymbol_sq_le ε ha hT htT e ξ

theorem normalized_frozenRootSymbol_sq_le (hd : 4 ≤ d) (ε : ℝ≥0)
    {a t T : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    (∫ ξ : Point d, frozenRootSymbol ε a t ξ ^ 2) / weyl d 1 ((d : ℝ) / 2) ≤
      (1 + T) ^ 2 *
        fullRadialMassBound ε 2 (fullWeightExponent ε) (fullWeightExponent ε) T
          (fullWeightExponent ε) := by
  have hT : 0 ≤ T := ht.trans htT
  have hm := integral_mono (integrable_frozenRootSymbol_sq ε ha hT htT hp e)
    ((integrable_fullFrequencyWeight ε 2 0 t hp e).const_mul ((1 + T) ^ 2))
    (frozenRootSymbol_sq_le ε ha hT htT e)
  rw [integral_const_mul] at hm
  have hW : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  exact ((div_le_div_of_nonneg_right hm hW.le).trans_eq (by rw [mul_div_assoc])).trans
    (mul_le_mul_of_nonneg_left (normalized_fullFrequencyWeight_zero_le hd ε 2 ht htT hp e he)
      (sq_nonneg _))

theorem integrable_frozenRootDirection_sq (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (t : ℝ) (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    Integrable (fun ξ => frozenRootDirection ε a t e ξ ^ 2) := by
  apply ((integrable_fullFrequencyWeight ε 2 0 t hp e).const_mul
    ((FrozenTrial.rootDerivativeBound a ha : ℝ) ^ 2 * (40 * ε + 2) ^ 2)).mono'
  · exact ((continuous_frozenRootDirection ε ha t e).pow 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact frozenRootDirection_sq_le ε ha t e ξ he

theorem normalized_frozenRootDirection_sq_le (hd : 4 ≤ d) (ε : ℝ≥0)
    {a t T : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    (∫ ξ : Point d, frozenRootDirection ε a t e ξ ^ 2) / weyl d 1 ((d : ℝ) / 2) ≤
      (FrozenTrial.rootDerivativeBound a ha : ℝ) ^ 2 * (40 * ε + 2) ^ 2 *
        fullRadialMassBound ε 2 (fullWeightExponent ε) (fullWeightExponent ε) T
          (fullWeightExponent ε) := by
  let C : ℝ := (FrozenTrial.rootDerivativeBound a ha : ℝ) ^ 2 * (40 * ε + 2) ^ 2
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpoint (ξ : Point d) :
      frozenRootDirection ε a t e ξ ^ 2 ≤ C *
        fullFrequencyWeight ε 2 (fullWeightExponent ε) t e ξ :=
    (frozenRootDirection_sq_le ε ha t e ξ he).trans
      (mul_le_mul_of_nonneg_left
        (fullFrequencyWeight_zero_le ε 2 (fullWeightExponent_pos ε).le t e ξ) hC)
  have hm := integral_mono (integrable_frozenRootDirection_sq ε ha t hp e he)
    ((integrable_fullFrequencyWeight ε 2 (fullWeightExponent ε) t hp e).const_mul C) hpoint
  rw [integral_const_mul] at hm
  have hW : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hb := (normalized_fullFrequencyWeight_le hd ε 2 (fullWeightExponent_pos ε)
    (fullWeightExponent_pos ε).le ht (fullWeightExponent_pos ε)
    (fullWeightExponent_decay ε) hp e he (fullWeightExponent_regularization_small ε)
    (fullWeightExponent_direction_small ε)).trans
      (fullRadialMassBound_mono ε 2 (fullWeightExponent_pos ε)
        (fullWeightExponent_pos ε).le ht htT (fullWeightExponent_pos ε).le)
  exact ((div_le_div_of_nonneg_right hm hW.le).trans_eq
    (by rw [mul_div_assoc])).trans (mul_le_mul_of_nonneg_left hb hC)

theorem uniform_frozenRoot_squared_moments (ε : ℝ≥0) {a T : ℝ}
    (ha : 0 < a) (_hT : 0 ≤ T) :
    ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∀ e : Point d, ‖e‖ = 1 →
        ((∫ ξ : Point d, frozenRootSymbol ε a t ξ ^ 2) +
          ∫ ξ : Point d, frozenRootDirection ε a t e ξ ^ 2) /
            weyl d 1 ((d : ℝ) / 2) ≤ C := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨((1 + T) ^ 2 +
    (FrozenTrial.rootDerivativeBound a ha : ℝ) ^ 2 * (40 * ε + 2) ^ 2) *
      fullRadialMassBound ε 2 (fullWeightExponent ε) (fullWeightExponent ε) T
        (fullWeightExponent ε), max D 4, ?_⟩
  intro d hd t ht htT e he
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  rw [add_div, add_mul]
  exact add_le_add (normalized_frozenRootSymbol_sq_le hd4 ε ha ht htT hp e he)
    (normalized_frozenRootDirection_sq_le hd4 ε ha ht htT hp e he)

end HighDimensionalNeumannPolya
