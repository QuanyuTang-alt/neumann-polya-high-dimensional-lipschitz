module

public import HighDimensionalNeumannPolya.TrialBandMoments

/-! The base band and the unsplit root. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace BandVolumes
variable {ε : ℝ≥0} {T t : ℝ} {e : Point d} (h : BandVolumes ε T t e)

theorem bandDecay_zero (ε : ℝ≥0) : bandDecay ε (0:Point d) = 1 :=
  by simp [bandDecay,momentumLength]

theorem intersection_indicator (ε : ℝ≥0) (t : ℝ) (v : Point d) :
    (∫ ξ, frozenIntersectionIndicator ε t v ξ) =
      volume.real (frozenSupportIntersection ε t v) := by
  rw [frozenIntersectionIndicator,integral_indicator (measurableSet_frozenSupportIntersection _ _ _),
    setIntegral_const,smul_eq_mul,mul_one]

theorem base_six (ε : ℝ≥0) (e v ξ : Point d) :
    pairBase ε e v ξ ≤ (pairBase ε e v ξ)^6 :=
  le_self_pow₀ (pairBase_ge _ _ _ _) (by decide)

include h

theorem intersection_volume (v : Point d) :
    volume.real (frozenSupportIntersection ε t v) ≤
      frozenOverlapMassBound ε 6 T * bandDecay ε v * unitWeyl d := by
  have hi : Integrable (frozenIntersectionIndicator ε t v) :=
    (continuous_const.continuousOn.integrableOn_compact (intersection_compact ε t v)
      ).integrable_indicator (measurableSet_frozenSupportIntersection _ _ _)
  rw [← intersection_indicator]
  refine (integral_mono hi (integrable_frozenPolynomialOverlap ε 6 t h.scale e v) ?_).trans
    ((h.overlap v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (bandDecay_pos ε v).le (bandDecay_le ε v) (by decide : 2 ≠ 0))
        (frozenOverlapMassBound_nonneg _ _ _)) (unitWeyl_pos h.dim).le))
  intro ξ
  unfold frozenIntersectionIndicator frozenPolynomialOverlap
  by_cases hx : ξ ∈ frozenSupportIntersection ε t v
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    exact one_le_pow₀ (pairBase_ge _ _ _ _)
  · rw [indicator_of_notMem hx,indicator_of_notMem hx]

theorem band_volume :
    volume.real (trialBand (d:=d) ε t) ≤ frozenOverlapMassBound ε 6 T * unitWeyl d := by
  simpa only [mass_identity,bandDecay_zero,mul_one] using h.intersection_volume 0

theorem root_mass (a : ℝ) :
    (∫ ξ in trialBand (d:=d) ε t, frozenRootSymbol ε a t ξ^2) ≤
      (1+T)*frozenOverlapMassBound ε 6 T*unitWeyl d := by
  have ht := h.time.trans h.top
  have hi : IntegrableOn (fun ξ : Point d => frozenRootSymbol ε a t ξ^2) (trialBand ε t) :=
    ((trialRoot_continuous ε a t).pow 2).continuousOn.integrableOn_compact (trialBand_compact _ _)
  have hh := (integrable_frozenPolynomialOverlap ε 6 t h.scale e 0).const_mul (1+T)
  rw [← integral_indicator (trialBand_measurable _ _)]
  refine (integral_mono (hi.integrable_indicator (trialBand_measurable _ _)) hh ?_).trans ?_
  · intro ξ
    change _ ≤ (1+T)*frozenPolynomialOverlap ε 6 t e 0 ξ
    by_cases hx : ξ ∈ trialBand ε t
    · rw [indicator_of_mem hx,frozenPolynomialOverlap,mass_identity,indicator_of_mem hx]
      exact ((trialBand_root_sq ε a t hx).trans (h.pairBounds 0 ξ).2.1).trans
        (mul_le_mul_of_nonneg_left (base_six ε e 0 ξ) (by positivity))
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (by positivity) (frozenPolynomialOverlap_nonneg _ _ _ _ _ _)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h.overlap 0) (show 0 ≤ 1+T by positivity)).trans_eq ?_
    rw [bandDecay_zero,one_pow,mul_one,mul_assoc]

end BandVolumes
end HighDimensionalNeumannPolya
