module

public import HighDimensionalNeumannPolya.DampedSquareTrace
public import HighDimensionalNeumannPolya.RadialMixedWords

/-!
The same-edge squared displacement in an actual radial damped factor.
Any pure projection complementary path is collapsed with its genuine
single-projection trace. A complementary supported damped factor may
be separated by arbitrary finite bounded radial paths.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem CompactRadialProfile.symbol_frozenSupported (z : CompactRadialProfile)
    {v t : ℝ} (hz : PhysicalSupported (d := d) 0 t (z.physical v)) :
    ∀ ξ : Point d, frozenXSymbol 0 ((d : ℝ) / 2) t ξ < 0 → (z.symbol v).symbol ξ = 0 := by
  intro ξ hξ
  have h := hz (physicalMomentum ξ) (by rwa [physicalXSymbol_physicalMomentum])
  change radialPhysicalProfile z.profile ((d : ℝ) / 2) v (physicalMomentum ξ) = 0 at h
  rw [radialPhysicalProfile_physicalMomentum] at h
  change (z.profile (shellX d v ξ) : ℂ) = 0
  rw [h, Complex.ofReal_zero]

def radialDampedSquareOperator (Ω : Opens (Point d)) (v t : ℝ)
    (z w : CompactRadialProfile) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  dampedSquareSandwich Ω 0 t hτ (z.symbol v) (w.symbol v)

def radialDampedSquareInsertionConstant (T : ℝ) (z w : CompactRadialProfile) : ℝ :=
  ((z.bound : ℝ) * w.bound) ^ 2 * frozenOverlapMassBound 0 0 T *
    displacementGaussianHeatConstant (fullWeightExponent 0 / 32) 4

theorem radialDampedSquareInsertionConstant_nonneg (T : ℝ) (z w : CompactRadialProfile) :
    0 ≤ radialDampedSquareInsertionConstant T z w :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (frozenOverlapMassBound_nonneg _ _ _))
    (displacementGaussianHeatConstant_pos _ _).le

def radialDampedSquareSingleConstant (T : ℝ) (z w : CompactRadialProfile) : ℝ :=
  (z.bound : ℝ) * w.bound * frozenOverlapMassBound 0 0 T *
    displacementGaussianHeatConstant (fullWeightExponent 0 / 32) 2

theorem radialDampedSquareOperator_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (z w : CompactRadialProfile)
    {v t : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (radialDampedSquareOperator Ω v t z w τ hτ) ∧
      operatorTrace (radialDampedSquareOperator Ω v t z w τ hτ) = 0 :=
  dampedSquareSandwich_trace_zero Ω hfinite 0 t hτ (z.symbol v) (w.symbol v)
    (z.symbol_frozenSupported (z.physical_supported hz))
    (w.symbol_frozenSupported (w.physical_supported hw))

theorem radialDampedSquareOperator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    hilbertSchmidtSq (radialDampedSquareOperator Ω v t z w τ hτ) ≤ ENNReal.ofReal
      (radialDampedSquareInsertionConstant T z w * relativeHeatMass Ω hfinite) := by
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  exact dampedSquareSandwich_heat_le Ω hfinite hpos hd 0 ht htT hp' hτ
    (z.symbol v) (w.symbol v)
    (z.symbol_frozenSupported (z.physical_supported hz))
    (w.symbol_frozenSupported (w.physical_supported hw))

theorem radialDampedSquareOperator_hilbertSchmidtNorm_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsHilbertSchmidt (radialDampedSquareOperator Ω v t z w τ hτ) ∧
      hilbertSchmidtNorm (radialDampedSquareOperator Ω v t z w τ hτ) ≤
        Real.sqrt (radialDampedSquareInsertionConstant T z w) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have h := radialDampedSquareOperator_heat_le Ω hfinite hpos hd z w hz hw ht htT hp hτ
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact hilbertSchmidtNorm_le_sqrt_product (radialDampedSquareInsertionConstant_nonneg T z w)
    (hilbertSchmidtNorm_sq_le_of_bound
      (mul_nonneg (radialDampedSquareInsertionConstant_nonneg T z w)
        (relativeHeatMass_nonneg Ω hfinite hpos hd)) h)

theorem radialDampedSquare_projection_trace_le_of_support (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : PhysicalSupported (d := d) 0 t (z.physical v))
    (hw : PhysicalSupported (d := d) 0 t (w.physical v))
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (positionProjection Ω * radialDampedSquareOperator Ω v t z w τ hτ) ∧
      ‖operatorTrace (positionProjection Ω * radialDampedSquareOperator Ω v t z w τ hτ)‖ ≤
        radialDampedSquareSingleConstant T z w * relativeHeatMass Ω hfinite := by
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  exact dampedSquare_projection_heat_le Ω hfinite hpos hd 0 ht htT hp' hτ
    (z.symbol v) (w.symbol v) (z.symbol_frozenSupported hz) (w.symbol_frozenSupported hw)

theorem radialDampedSquareOperator_left_product (Ω : Opens (Point d)) (v t T : ℝ)
    (us : List CompactRadialProfile) (z w : CompactRadialProfile)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    projectionFreeProduct (us.map (fun u => u.letter (d := d) T v)) *
      radialDampedSquareOperator Ω v t z w τ hτ =
        radialDampedSquareOperator Ω v t (CompactRadialProfile.withEndpoint us z) w τ hτ := by
  rw [radialProjectionWord_freeProduct, radialDampedSquareOperator, radialDampedSquareOperator,
    dampedSquareSandwich, dampedSquareSandwich,
    ← mul_assoc, ← mul_assoc, CompactRadialProfile.product_endpoint_operator]

theorem radialDampedSquare_projectionWord_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (us : List CompactRadialProfile) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hs : ∀ u ∈ us, v + u.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let letters := us.map (fun u => u.letter (d := d) T v)
    let Q := radialDampedSquareOperator Ω v t z w τ hτ
    IsTraceClass (Q * projectionWord (positionProjection Ω) letters) ∧
      ‖operatorTrace (Q * projectionWord (positionProjection Ω) letters)‖ ≤
        (2 * Real.sqrt (radialDampedSquareInsertionConstant T z w) * radialCommutatorBudget T us +
          radialDampedSquareSingleConstant T (CompactRadialProfile.withEndpoint us z) w) *
            relativeHeatMass Ω hfinite := by
  let letters := us.map (fun u => u.letter (d := d) T v)
  let U := projectionFreeProduct letters
  let P := positionProjection Ω
  let Q := radialDampedSquareOperator Ω v t z w τ hτ
  let z' := CompactRadialProfile.withEndpoint us z
  let Q' := radialDampedSquareOperator Ω v t z' w τ hτ
  have hQclass : IsTraceClass Q :=
    (radialDampedSquareOperator_trace_zero Ω hfinite z w hz hw hτ).1
  have hQ := radialDampedSquareOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w
    hz hw ht htT hp hτ
  have hc : ∀ u ∈ letters, ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
    exact y.letter_controlled Ω hfinite hpos hd (hs y hy) ht htT hp
  have hUQ : U * Q = Q' := radialDampedSquareOperator_left_product Ω v t T us z w hτ
  have hetrace : operatorTrace (Q * (P * U)) = operatorTrace (P * Q') := by
    have hs1 := operatorTrace_cyclic (hQclass.comp_right P) U
    have hs2 := operatorTrace_cyclic (hQclass.comp_left U) P
    calc
      _ = operatorTrace (U * (Q * P)) := by
        simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hs1.symm
      _ = operatorTrace (P * (U * Q)) := by
        simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hs2.symm
      _ = _ := by rw [hUQ]
  have hsingle := radialDampedSquare_projection_trace_le_of_support Ω hfinite hpos hd z' w
    (CompactRadialProfile.withEndpoint_supported us z hz) (w.physical_supported hw)
    ht htT hp hτ
  have hnSingle : ‖operatorTrace (Q * (P * U))‖ ≤
      radialDampedSquareSingleConstant T z' w * relativeHeatMass Ω hfinite := by
    rw [hetrace]
    exact hsingle.2
  have h := onePositionFactor_projectionWord_trace_le P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (Real.sqrt_nonneg _) letters hc hQ.1 hQ.2 (hQclass.comp_right (P * U)) hnSingle
  rw [(radialProjectionWord_budgets (d := d) T v us).2.1] at h
  exact h

theorem radialDampedSquare_supportedPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w x y : CompactRadialProfile) (us vs : List RadialPathFactor)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hx : v + x.radius ≤ t) (hy : v + y.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let Q := radialDampedSquareOperator Ω v t z w τ hτ
    let S := radialDampedOperator Ω v x y τ hτ
    let Y := radialPathOperator Ω v τ hτ us
    let Z := radialPathOperator Ω v τ hτ vs
    IsTraceClass (Q * Y * S * Z) ∧
      ‖operatorTrace (Q * Y * S * Z)‖ ≤
        radialPathBudget τ us * radialPathBudget τ vs *
          Real.sqrt (radialDampedSquareInsertionConstant T z w) *
            Real.sqrt (radialDampedSquareConstant T x y) * relativeHeatMass Ω hfinite := by
  have hQ := radialDampedSquareOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w
    hz hw ht htT hp hτ
  have hS := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd x y hx hy ht htT hp hτ
  have h := twoPositionFactors_relativeTrace_le hQ.1 hS.1
    (radialPathOperator Ω v τ hτ us) (radialPathOperator Ω v τ hτ vs)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hQ.2 hS.2
  refine ⟨h.1, h.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul (radialPathOperator_norm_le Ω v hτ us)
      (radialPathOperator_norm_le Ω v hτ vs) (norm_nonneg _) (radialPathBudget_nonneg τ us))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
          (relativeHeatMass_nonneg Ω hfinite hpos hd)

end HighDimensionalNeumannPolya
