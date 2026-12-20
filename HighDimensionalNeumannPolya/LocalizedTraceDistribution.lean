module

public import HighDimensionalNeumannPolya.TraceDistribution
public import HighDimensionalNeumannPolya.RegularizedMoment

/-! Concrete realization of the two finite measures for all tests vanishing
below a single positive level. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {A : FreeL2 d →L[ℂ] FreeL2 d} {δ V a : ℝ} {b : Point d → ℝ}

def localizedTraceDistribution (e : TraceEigenbasis A) (hc : IsTraceClass A)
    (hδ : 0 < δ) (V : ℝ) (hb : HasCompactSupport b) : TraceDistribution where
  spectral := e.highMeasure hc hδ
  spectral_finite := inferInstance
  classical := ENNReal.ofReal V • (volume.restrict (tsupport b)).map b
  classical_finite := by
    have : IsFiniteMeasure (volume.restrict (tsupport b)) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem localizedTraceDistribution_free (e : TraceEigenbasis A) (hc : IsTraceClass A)
    (hδ : 0 < δ) (hV : 0 ≤ V) (hb : HasCompactSupport b) (hm : Measurable b)
    {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : f 0 = 0) :
    (∫ y, f y ∂(localizedTraceDistribution e hc hδ V hb).classical) =
      V * ∫ ξ, f (b ξ) := by
  dsimp only [localizedTraceDistribution]
  rw [integral_smul_measure, ENNReal.toReal_ofReal hV, smul_eq_mul,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  congr 1
  exact setIntegral_eq_integral_of_ae_compl_eq_zero (Filter.Eventually.of_forall
    fun ξ hξ => by rw [image_eq_zero_of_notMem_tsupport hξ, hf₀])

theorem localizedTraceDistribution_eval (e : TraceEigenbasis A) (hc : IsTraceClass A)
    (hA : IsSelfAdjoint A) (hδ : 0 < δ) (hV : 0 ≤ V)
    (hb : HasCompactSupport b) (hm : Measurable b)
    {f : ℝ → ℝ} (hf : Continuous f) (hz : ∀ y < δ, f y = 0) :
    (localizedTraceDistribution e hc hδ V hb).eval f =
      (operatorTrace (realTestOperator f A)).re - V * ∫ ξ, f (b ξ) := by
  rw [TraceDistribution.eval, localizedTraceDistribution_free e hc hδ hV hb hm hf.measurable
    (hz 0 hδ), e.trace_eq_highMeasure hc hA hδ hf hz]
  rfl

namespace NormalizedDomain

def regularizedDistribution (X : NormalizedDomain) (ha : 0 < a) (hδ : 0 < δ) : TraceDistribution :=
  let hc := rawUntruncatedSquareNumerator_isTraceClass X.Ω.domain X.Ω.volume_lt_top ha
  let e := hc.eigenbasis (rawUntruncatedSquareNumerator_selfAdjoint X.Ω.domain ha)
  localizedTraceDistribution e hc hδ X.Ω.vol (support_rawShellValue X.d ha)

theorem regularizedDistribution_eval (X : NormalizedDomain) (ha : 0 < a) (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : Continuous f) (hz : ∀ y < δ, f y = 0) :
    (X.regularizedDistribution ha hδ).eval f = X.regularized ha f := by
  let hc := rawUntruncatedSquareNumerator_isTraceClass X.Ω.domain X.Ω.volume_lt_top ha
  let hs := rawUntruncatedSquareNumerator_selfAdjoint X.Ω.domain ha
  exact localizedTraceDistribution_eval (hc.eigenbasis hs) hc hs hδ X.Ω.vol_pos.le
    (support_rawShellValue X.d ha) (continuous_rawShellValue _ _).measurable hf hz

end NormalizedDomain

end HighDimensionalNeumannPolya
