module

public import HighDimensionalNeumannPolya.RawConvexRelativeTraceIncrement
public import HighDimensionalNeumannPolya.DyadicTraceTelescope

/-!
The literal raw untruncated numerator and its relative smooth trace.
Since the raw shell never exceeds d/2, the dyadic telescope reaches an
exact stationary endpoint. Its tail bound is uniform in d >= 4.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def rawUntruncatedCoefficient {a : ℝ} (ha : 0 < a) (z : FixedProductPowers) :
    BoundedSymbol (Point d) :=
  rawConvexSupportedSymbol ha 0 0 ⟨z, 0, 0⟩

theorem rawUntruncatedCoefficient_value {a : ℝ} (ha : 0 < a)
    (z : FixedProductPowers) (ξ : Point d) :
    (rawUntruncatedCoefficient ha z).symbol ξ =
      (shellX d 0 ξ ^ z.m * FrozenTrial.cutoffRoot a (shellX d 0 ξ) ^ (z.n + 1) : ℝ) := by
  change (physicalRealSymbol (rawPhysicalConvexProduct a 0 0 ⟨z, 0, 0⟩) ξ : ℂ) = _
  rw [rawPhysicalConvexProduct_symbol]
  simp only [pow_zero, mul_one]

def rawUntruncatedNumerator (Ω : Opens (Point d)) {a : ℝ} (ha : 0 < a)
    (τ : ℝ≥0) (hτ : 0 < τ) : FreeL2 d →L[ℂ] FreeL2 d :=
  let w (z : FixedProductPowers) := (rawUntruncatedCoefficient ha z).operator volume
  let u := w fixedLowXRootPowers
  threeWeightNumerator (positionProjection Ω) u (w fixedLowXXRootPowers)
    (w fixedLowXSquarePowers) (u * dampedPositionOperator Ω τ hτ * u)

theorem rawRetainedCoefficient_stationary {a R : ℝ} (ha : 0 < a)
    (hR : (d : ℝ) / 2 ≤ R) (z : FixedProductPowers) :
    (rawRetainedCoefficient (d := d) ha R z).operator volume =
      (rawUntruncatedCoefficient ha z).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rw [rawRetainedCoefficient_symbol, rawUntruncatedCoefficient_value,
    radialRetainedCutoff_eq_one ((show shellX d 0 ξ ≤ (d : ℝ) / 2 from by
      simpa only [add_zero] using shellX_le d 0 ξ).trans hR),
    mul_one]

theorem rawRetainedNumerator_stationary (Ω : Opens (Point d)) {a R : ℝ}
    (ha : 0 < a) (hR : (d : ℝ) / 2 ≤ R) (τ : ℝ≥0) (hτ : 0 < τ) :
    rawRetainedNumerator Ω ha R τ hτ = rawUntruncatedNumerator Ω ha τ hτ := by
  change threeWeightNumerator (positionProjection Ω)
    ((rawRetainedCoefficient ha R fixedLowXRootPowers).operator volume)
    ((rawRetainedCoefficient ha R fixedLowXXRootPowers).operator volume)
    ((rawRetainedCoefficient ha R fixedLowXSquarePowers).operator volume)
    ((rawRetainedCoefficient ha R fixedLowXRootPowers).operator volume *
      dampedPositionOperator Ω τ hτ *
      (rawRetainedCoefficient ha R fixedLowXRootPowers).operator volume) = _
  simp only [rawRetainedCoefficient_stationary ha hR, rawUntruncatedNumerator]

theorem rawRetainedClassicalValue_stationary (a : ℝ) {R : ℝ}
    (hR : (d : ℝ) / 2 ≤ R) (ξ : Point d) :
    rawRetainedClassicalValue a R ξ = FrozenTrial.cutoffM a (shellX d 0 ξ) :=
  rawRetainedClassicalValue_eq_untruncated a R ξ
    ((show shellX d 0 ξ ≤ (d : ℝ) / 2 from by
      simpa only [add_zero] using shellX_le d 0 ξ).trans hR)

def rawUntruncatedRelativeSmoothTrace (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℂ) : ℂ :=
  operatorTrace (cfc (fun z : ℂ => f z.re) (rawUntruncatedNumerator Ω ha τ hτ)) -
    (domainVolume (Ω : Set (Point d)) : ℂ) *
      ∫ ξ : Point d, f (FrozenTrial.cutoffM a (shellX d 0 ξ))

theorem rawRetainedRelativeSmoothTrace_stationary (Ω : Opens (Point d)) {a R : ℝ}
    (ha : 0 < a) (hR : (d : ℝ) / 2 ≤ R) (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℂ) :
    rawRetainedRelativeSmoothTrace Ω ha R τ hτ f =
      rawUntruncatedRelativeSmoothTrace Ω ha τ hτ f := by
  simp only [rawRetainedRelativeSmoothTrace, rawUntruncatedRelativeSmoothTrace,
    rawRetainedNumerator_stationary Ω ha hR τ hτ, rawRetainedClassicalValue_stationary a hR]

theorem rawUntruncatedNumerator_smooth_isTraceClass {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a : ℝ}
    (ha : 0 < a) (τ : ℝ≥0) (hτ : 0 < τ) :
    IsTraceClass (cfc (fun z : ℂ => f z.re) (rawUntruncatedNumerator Ω ha τ hτ)) := by
  have he : rawConvexDampedNumerator Ω ha ((d : ℝ) / 2) τ hτ 0 =
      rawUntruncatedNumerator Ω ha τ hτ := by
    rw [rawConvexDampedNumerator_zero, rawRetainedNumerator_stationary Ω ha le_rfl]
  rw [← he]
  exact smoothHilbertSchmidt_cfc_isTraceClass hf hcomp hf₀ hf'
    (rawConvexDampedNumerator_selfAdjoint Ω ha _ τ hτ 0)
    (rawConvexDampedNumerator_isHilbertSchmidt Ω hfinite hpos hd ha
      (by positivity) (by norm_num) (by norm_num) τ hτ)

theorem uniform_rawUntruncatedRelativeSmoothTrace_radialTail {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (hf'' : deriv (deriv f) 0 = 0)
    (p : ℝ≥0) (hp : ∀ x, ‖deriv f x‖ ≤ p)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv (deriv f) x‖ ≤ q) {a : ℝ} (ha : 0 < a)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 4 ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ R : ℝ, 1 ≤ R → a ≤ R →
          ‖rawUntruncatedRelativeSmoothTrace Ω ha τ hτ f -
              rawRetainedRelativeSmoothTrace Ω ha R τ hτ f‖ ≤
            C * Real.exp (-(fullWeightExponent 0 / 32) * R) * relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, hstep⟩ := uniform_rawRetainedRelativeSmoothTrace_increment
    hf hcomp hf₀ hf' hf'' p hp q hq ha τ hτ
  have hη : 0 < fullWeightExponent 0 / 32 := div_pos (fullWeightExponent_pos 0) (by norm_num)
  have hden : 0 < 1 - Real.exp (-(fullWeightExponent 0 / 32)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη))
  refine ⟨C / (1 - Real.exp (-(fullWeightExponent 0 / 32))), div_nonneg hC hden.le, ?_⟩
  intro d hd Ω hfinite hpos R hR haR
  obtain ⟨n, hn⟩ := exists_nat_ge ((d : ℝ) / 2)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hnR : (d : ℝ) / 2 ≤ expandingDyadicRadius R n :=
    hn.trans ((by linarith only [hR0] : (n : ℝ) ≤ R + n).trans (expandingDyadicRadius_ge_add hR n))
  have h := norm_dyadic_telescope_le (rawRetainedRelativeSmoothTrace Ω ha · τ hτ f)
    hC (relativeHeatMass_nonneg Ω hfinite hpos hd) hη hR (fun k => by
      rw [expandingDyadicRadius_succ]
      have hk : R ≤ expandingDyadicRadius R k := expandingDyadicRadius_ge hR0 k
      exact hstep d hd Ω hfinite hpos _ (hR.trans hk) (haR.trans hk)) n
  rw [rawRetainedRelativeSmoothTrace_stationary Ω ha hnR τ hτ f] at h
  exact h.trans_eq (by ring)

end HighDimensionalNeumannPolya
