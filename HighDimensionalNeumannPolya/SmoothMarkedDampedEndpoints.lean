module

public import HighDimensionalNeumannPolya.SmoothMarkedRadialControls

/-!
Explicit small-factor estimates for actual damped endpoints. The
marked endpoint keeps the original physical support, and its scalar
controls depend only on the original profile and supplied mark bounds.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

namespace CompactRadialProfile

def markedPolynomialControl (u : CompactRadialProfile) (b K : ℝ≥0) : ℝ :=
  (u.markedValueControl b : ℝ) + 2 * u.markedDerivativeControl b K

theorem markedPolynomialControl_nonneg (u : CompactRadialProfile) (b K : ℝ≥0) :
    0 ≤ u.markedPolynomialControl b K := by
  unfold markedPolynomialControl
  positivity

variable {d : ℕ}

theorem markedBy_physical_supported (u : CompactRadialProfile) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) {v t : ℝ}
    (hu : PhysicalSupported (d := d) 0 t (u.physical v)) :
    PhysicalSupported (d := d) 0 t ((u.markedBy g hg v).physical v) := by
  intro y hy
  change u.profile (physicalXSymbol 0 ((d : ℝ) / 2) v y) *
    g (physicalXSymbol 0 ((d : ℝ) / 2) v y - v) = 0
  have hz := hu y hy
  change u.profile (physicalXSymbol 0 ((d : ℝ) / 2) v y) = 0 at hz
  rw [hz, zero_mul]

theorem markedBy_physical_control (u : CompactRadialProfile) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (η b K : ℝ≥0)
    (hb : ∀ s, |g s| ≤ (η : ℝ) * b) (hK : LipschitzWith (η * K) g) (v t : ℝ) :
    PhysicalPolynomialControl (d := d) 0 t 1
      ((η : ℝ) * u.markedPolynomialControl b K) ((u.markedBy g hg v).physical v) := by
  have hs : ∀ s, |(u.markedBy g hg v).profile s| ≤ η * u.markedValueControl b := by
    intro s
    simpa only [markedValueControl, NNReal.coe_mul, mul_assoc] using
      u.markedBy_abs_le g hg hb v s
  have hD : ∀ s, |deriv (u.markedBy g hg v).profile s| ≤
      η * u.markedDerivativeControl b K := by
    intro s
    simpa only [markedDerivativeControl, NNReal.coe_mul, NNReal.coe_add,
      mul_add, mul_assoc] using u.markedBy_deriv_le g hg hK hb v s
  have hc := radialPhysicalProfile_polynomialControl (d := d)
    ((u.markedBy g hg v).smooth.of_le (by norm_num))
      (η * u.markedValueControl b) (η * u.markedDerivativeControl b K) hs hD v t
  have he : (η * u.markedValueControl b : ℝ≥0) +
      2 * (η * u.markedDerivativeControl b K : ℝ≥0) =
        (η : ℝ) * u.markedPolynomialControl b K := by
    simp only [NNReal.coe_mul, markedPolynomialControl]
    ring
  rw [he] at hc
  exact hc

end CompactRadialProfile

def smoothMarkedDampedSquareConstant (T : ℝ) (b K : ℝ≥0)
    (z w : CompactRadialProfile) : ℝ :=
  (z.markedPolynomialControl b K * w.polynomialBound) ^ 2 *
    frozenOverlapMassBound 0 4 T *
      displacementGaussianHeatConstant (fullWeightExponent 0 / 32) 2

def smoothMarkedDampedSingleConstant (T : ℝ) (b K : ℝ≥0)
    (z w : CompactRadialProfile) : ℝ :=
  z.markedPolynomialControl b K * w.polynomialBound *
    frozenOverlapMassBound 0 2 T *
      displacementGaussianHeatConstant (fullWeightExponent 0 / 32) 1

theorem smoothMarkedDampedSquareConstant_nonneg (T : ℝ) (b K : ℝ≥0)
    (z w : CompactRadialProfile) :
    0 ≤ smoothMarkedDampedSquareConstant T b K z w :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (frozenOverlapMassBound_nonneg _ _ _))
    (displacementGaussianHeatConstant_pos _ _).le

theorem smoothMarkedDampedSingleConstant_nonneg (T : ℝ) (b K : ℝ≥0)
    (z w : CompactRadialProfile) :
    0 ≤ smoothMarkedDampedSingleConstant T b K z w :=
  mul_nonneg (mul_nonneg (mul_nonneg (z.markedPolynomialControl_nonneg b K)
    w.polynomialBound_nonneg) (frozenOverlapMassBound_nonneg _ _ _))
      (displacementGaussianHeatConstant_pos _ _).le

variable {d : ℕ}

theorem smoothMarkedRadialDamped_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (η b K : ℝ≥0) (hb : ∀ s, |g s| ≤ (η : ℝ) * b)
    (hK : LipschitzWith (η * K) g) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : PhysicalSupported (d := d) 0 t (z.physical v))
    (hw : PhysicalSupported (d := d) 0 t (w.physical v))
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    hilbertSchmidtSq (radialDampedOperator Ω v (z.markedBy g hg v) w τ hτ) ≤
      ENNReal.ofReal ((η : ℝ) ^ 2 * smoothMarkedDampedSquareConstant T b K z w *
        relativeHeatMass Ω hfinite) := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  rw [radialDampedOperator_eq_supported_of_support Ω _ w
    (z.markedBy_physical_supported g hg hz) hw hτ]
  have h := supportedDampedOperator_heat_le Ω hfinite hpos hd hτ
    ((z.markedBy g hg v).physical_smooth v) (w.physical_smooth v)
      (z.markedBy_physical_supported g hg hz) hw
        (mul_nonneg η.coe_nonneg (z.markedPolynomialControl_nonneg b K)) w.polynomialBound_nonneg
          (z.markedBy_physical_control g hg η b K hb hK v t) (w.physical_control v t)
            ht htT hp' e he
  exact h.trans_eq (by
    congr 1
    unfold smoothMarkedDampedSquareConstant relativeHeatMass
    ring)

theorem smoothMarkedRadialDamped_hilbertSchmidtNorm_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (η b K : ℝ≥0) (hb : ∀ s, |g s| ≤ (η : ℝ) * b)
    (hK : LipschitzWith (η * K) g) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : PhysicalSupported (d := d) 0 t (z.physical v))
    (hw : PhysicalSupported (d := d) 0 t (w.physical v))
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsHilbertSchmidt (radialDampedOperator Ω v (z.markedBy g hg v) w τ hτ) ∧
      hilbertSchmidtNorm (radialDampedOperator Ω v (z.markedBy g hg v) w τ hτ) ≤
        η * Real.sqrt (smoothMarkedDampedSquareConstant T b K z w) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have h := smoothMarkedRadialDamped_heat_le Ω hfinite hpos hd g hg η b K hb hK z w
    hz hw ht htT hp hτ
  have hC := smoothMarkedDampedSquareConstant_nonneg T b K z w
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt (mul_nonneg η.coe_nonneg (Real.sqrt_nonneg _))
  simpa only [mul_pow, Real.sq_sqrt hC, mul_assoc] using
    hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (mul_nonneg (sq_nonneg _) hC) hB) h

theorem smoothMarkedRadialDamped_projection_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (η b K : ℝ≥0) (hb : ∀ s, |g s| ≤ (η : ℝ) * b)
    (hK : LipschitzWith (η * K) g) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : PhysicalSupported (d := d) 0 t (z.physical v))
    (hw : PhysicalSupported (d := d) 0 t (w.physical v))
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (positionProjection Ω * radialDampedOperator Ω v (z.markedBy g hg v) w τ hτ) ∧
      ‖operatorTrace (positionProjection Ω *
        radialDampedOperator Ω v (z.markedBy g hg v) w τ hτ)‖ ≤
          η * smoothMarkedDampedSingleConstant T b K z w * relativeHeatMass Ω hfinite := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  rw [radialDampedOperator_eq_supported_of_support Ω _ w
    (z.markedBy_physical_supported g hg hz) hw hτ]
  have h := singleSupportedDamped_projection_trace Ω hfinite hpos hd hτ
    ((z.markedBy g hg v).physical_smooth v) (w.physical_smooth v)
      (z.markedBy_physical_supported g hg hz) hw
        (mul_nonneg η.coe_nonneg (z.markedPolynomialControl_nonneg b K)) w.polynomialBound_nonneg
          (z.markedBy_physical_control g hg η b K hb hK v t) (w.physical_control v t)
            ht htT hp' e he
  refine ⟨h.1, h.2.2.trans_eq ?_⟩
  unfold smoothMarkedDampedSingleConstant
  ring

end HighDimensionalNeumannPolya
