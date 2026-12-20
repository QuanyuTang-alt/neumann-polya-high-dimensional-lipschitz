module

public import HighDimensionalNeumannPolya.SupportedRootDifference
public import HighDimensionalNeumannPolya.SpectrumTail

/-!
The actual normalized difference of the nonradial source multiplier
integrated against the indicator Fourier power measure. Small
displacements and the complementary tail both retain the heat-loss
factor of the domain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem frozenRootDifference_le_size (ε : ℝ≥0) (a t : ℝ) (v ξ : Point d) :
    frozenRootDifference ε a t v ξ ≤
      2 * (frozenRootSymbol ε a t ξ ^ 2 + frozenRootSymbol ε a t (ξ + v) ^ 2) := by
  unfold frozenRootDifference
  nlinarith only [sq_nonneg (frozenRootSymbol ε a t ξ + frozenRootSymbol ε a t (ξ + v))]

theorem integrable_frozenRootDifference (hd : 0 < d) (ε : ℝ≥0)
    {a t T : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) (v : Point d) :
    Integrable (frozenRootDifference ε a t v) := by
  obtain ⟨e, he, hv⟩ := exists_physicalDisplacementDirection hd v
  have hi := integrable_frozenRootSymbol_sq ε ha (ht.trans htT) htT hp e
  apply ((hi.add (hi.comp_add_right v)).const_mul (2 : ℝ)).mono'
  · have hc : Continuous (frozenRootSymbol (d := d) ε a t) :=
      (FrozenTrial.cutoffRoot_continuous a).comp (frozenXSymbol_continuous ε _ t)
    exact ((hc.sub (hc.comp (continuous_id.add continuous_const))).pow 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact frozenRootDifference_le_size ε a t v ξ

def frozenRootDifferenceIntegral (ε : ℝ≥0) (a t : ℝ) (v : Point d) : ℝ :=
  (∫ ξ : Point d, frozenRootDifference ε a t v ξ) / weyl d 1 ((d : ℝ) / 2)

theorem frozenRootDifferenceIntegral_nonneg (ε : ℝ≥0) (a t : ℝ) (v : Point d) :
    0 ≤ frozenRootDifferenceIntegral ε a t v := by
  apply div_nonneg (integral_nonneg fun ξ => sq_nonneg _)
  unfold weyl
  exact mul_nonneg (mul_nonneg (omega_pos d).le zero_le_one) (Real.rpow_nonneg (by positivity) _)

theorem measurable_frozenRootDifferenceIntegral (ε : ℝ≥0) (a t : ℝ) :
    Measurable (frozenRootDifferenceIntegral (d := d) ε a t) := by
  have hc : Continuous (frozenRootSymbol (d := d) ε a t) :=
    (FrozenTrial.cutoffRoot_continuous a).comp (frozenXSymbol_continuous ε _ t)
  have hj : Continuous (fun z : Point d × Point d => frozenRootDifference ε a t z.1 z.2) :=
    ((hc.comp continuous_snd).sub (hc.comp (continuous_snd.add continuous_fst))).pow 2
  exact hj.measurable.stronglyMeasurable.integral_prod_right'.measurable.div_const _

def rootMassBound (ε : ℝ≥0) (T : ℝ) : ℝ :=
  fullRadialMassBound ε 2 (fullWeightExponent ε) (fullWeightExponent ε) T (fullWeightExponent ε)

theorem rootMassBound_nonneg (ε : ℝ≥0) (T : ℝ) : 0 ≤ rootMassBound ε T :=
  fullRadialMassBound_nonneg ε 2 (fullWeightExponent_pos ε) _ _ _

theorem frozenRootDifferenceIntegral_size_le (hd : 4 ≤ d) (ε : ℝ≥0)
    {a t T : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) (v : Point d) :
    frozenRootDifferenceIntegral ε a t v ≤ 4 * (1 + T) ^ 2 * rootMassBound ε T := by
  obtain ⟨e, he, hv⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) v
  have hi := integrable_frozenRootSymbol_sq ε ha (ht.trans htT) htT hp e
  have hm := integral_mono (integrable_frozenRootDifference (by omega) ε ha ht htT hp v)
    ((hi.add (hi.comp_add_right v)).const_mul (2 : ℝ)) (frozenRootDifference_le_size ε a t v)
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul, integral_add hi (hi.comp_add_right v),
    integral_add_right_eq_self (fun ξ : Point d => frozenRootSymbol ε a t ξ ^ 2) v] at hm
  have hW : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hdiv := div_le_div_of_nonneg_right hm hW.le
  rw [mul_div_assoc, add_div] at hdiv
  have hb := normalized_frozenRootSymbol_sq_le hd ε ha ht htT hp e he
  exact (hdiv.trans (mul_le_mul_of_nonneg_left (add_le_add hb hb)
    (by norm_num))).trans_eq (by unfold rootMassBound; ring)

theorem integrable_frozenRootDifferenceIntegral (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a t T : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) :
    Integrable (frozenRootDifferenceIntegral ε a t) (indicatorSpectrum Ω hfinite) := by
  let := indicatorSpectrum_isProbability Ω hfinite hpos
  apply (integrable_const (4 * (1 + T) ^ 2 * rootMassBound ε T)).mono'
  · exact (measurable_frozenRootDifferenceIntegral ε a t).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (frozenRootDifferenceIntegral_nonneg ε a t v)]
      exact frozenRootDifferenceIntegral_size_le hd ε ha ht htT hp v

def rootDifferenceHeatConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (T : ℝ) : ℝ :=
  (12 * rootDifferenceConstant ε a ha + 4 * (1 + T) ^ 2 / tailHeatDeficit 1) * rootMassBound ε T

theorem rootDifferenceHeatConstant_nonneg (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (T : ℝ) :
    0 ≤ rootDifferenceHeatConstant ε a ha T := by
  exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (rootDifferenceConstant_nonneg ε ha))
    (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)).le)) (rootMassBound_nonneg ε T)

theorem integral_frozenRootDifferenceIntegral_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a t T : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) :
    (∫ v, frozenRootDifferenceIntegral ε a t v ∂indicatorSpectrum Ω hfinite) ≤
      rootDifferenceHeatConstant ε a ha T * normalizedHeatLoss Ω hfinite (1 / 4) := by
  let C₁ := 2 * rootDifferenceConstant ε a ha * rootMassBound ε T
  let C₂ := 4 * (1 + T) ^ 2 * rootMassBound ε T
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg (by norm_num)
    (rootDifferenceConstant_nonneg ε ha)) (rootMassBound_nonneg ε T)
  have hC₂ : 0 ≤ C₂ := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (rootMassBound_nonneg ε T)
  have hpoint (v : Point d) : frozenRootDifferenceIntegral ε a t v ≤
      C₁ * smallDisplacementProfile 1 v + C₂ * spectrumTailProfile 1 v := by
    by_cases hv : momentumLength v ≤ 1
    · rw [smallDisplacementProfile, indicator_of_mem hv]
      apply (normalized_frozenRootDifference_small_le hd ε ha ht htT hp v hv).trans
      exact (show 2 * rootDifferenceConstant ε a ha * momentumLength v ^ 2 * rootMassBound ε T =
        C₁ * momentumLength v ^ 2 by dsimp only [C₁]; ring).le.trans
          (le_add_of_nonneg_right (mul_nonneg hC₂ (spectrumTailProfile_nonneg 1 v)))
    · rw [spectrumTailProfile, indicator_of_mem (lt_of_not_ge hv), mul_one]
      exact (frozenRootDifferenceIntegral_size_le hd ε ha ht htT hp v).trans
        (le_add_of_nonneg_left (mul_nonneg hC₁ (smallDisplacementProfile_nonneg 1 v)))
  have hi₁ := (integrable_smallDisplacementProfile Ω hfinite hpos 1).const_mul C₁
  have hi₂ := (integrable_spectrumTailProfile Ω hfinite hpos 1).const_mul C₂
  have hm := integral_mono (integrable_frozenRootDifferenceIntegral Ω hfinite hpos hd ε ha ht htT hp)
    (hi₁.add hi₂) hpoint
  simp only [Pi.add_apply] at hm
  rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul] at hm
  have h₁ := smallDisplacementMoment_le Ω hfinite hpos (by norm_num : (0 : ℝ) < 1) le_rfl
  have h₂ := integral_spectrumTailProfile_le Ω hfinite hpos (by norm_num : (0 : ℝ) < 1)
  exact (hm.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ hC₁)
    (mul_le_mul_of_nonneg_left h₂ hC₂))).trans_eq (by
      dsimp only [C₁, C₂, rootDifferenceHeatConstant]
      ring)

end HighDimensionalNeumannPolya
