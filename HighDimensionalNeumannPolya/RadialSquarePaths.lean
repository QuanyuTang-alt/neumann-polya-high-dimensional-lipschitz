module

public import HighDimensionalNeumannPolya.RadialDampedSquarePaths
public import HighDimensionalNeumannPolya.SinglePositionProfileTrace

/-!
The same-edge squared displacement in a position kernel with actual
compact radial endpoints. Both possible complementary paths retain
the source's relative heat bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem frozenSupported_positionSandwich_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (β : ℝ≥0) (t : ℝ)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0) :
    IsTraceClass (l.operator volume * positionProjection Ω * u.operator volume) := by
  have hlc : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.conjugate.symbol ξ = 0 := by
    intro ξ hξ
    change (starRingEnd ℂ) (l.symbol ξ) = 0
    rw [hl ξ hξ, map_zero]
  have hA := nonnegativeDensity_fourierSandwich_trace (positionSymbol Ω) l.conjugate u
    (integrable_positionIndicator Ω hfinite) (conj_positionIndicator Ω)
    (positionIndicator_re_nonneg Ω)
    (frozenSupported_memLp β t l.conjugate hlc) (frozenSupported_memLp β t u hu)
  have he : l.conjugate.conjugate.operator volume = l.operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    exact starRingEnd_self_apply _
  have hP : fourierConjugateSymbol (positionSymbol Ω) = positionProjection Ω := by
    apply ContinuousLinearMap.ext
    intro f
    rfl
  rw [he, hP] at hA
  exact hA.1

def radialSquareOperator (Ω : Opens (Point d)) (v t : ℝ)
    (z w : CompactRadialProfile) : FreeL2 d →L[ℂ] FreeL2 d :=
  (z.symbol v).operator volume *
    shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) 0 t) *
      (w.symbol v).operator volume

theorem radialSquareOperator_eq_supported_of_support (Ω : Opens (Point d))
    (z w : CompactRadialProfile) {v t : ℝ}
    (hz : PhysicalSupported (d := d) 0 t (z.physical v))
    (hw : PhysicalSupported (d := d) 0 t (w.physical v)) :
    radialSquareOperator Ω v t z w =
      supportedSquarePositionOperator Ω (z.physical_smooth v) (w.physical_smooth v) hz hw := by
  change _ = (supportedPolynomialBoundedSymbol _ _).operator volume *
    (shellDoubleCommutator Ω _ * (supportedPolynomialBoundedSymbol _ _).operator volume)
  rw [z.physical_symbol_operator_of_supported hz, w.physical_symbol_operator_of_supported hw]
  exact mul_assoc _ _ _

theorem radialSquareOperator_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (z w : CompactRadialProfile)
    {v t : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t) :
    IsTraceClass (radialSquareOperator Ω v t z w) ∧
      operatorTrace (radialSquareOperator Ω v t z w) = 0 := by
  have hA := frozenSupported_positionSandwich_isTraceClass Ω hfinite 0 t (z.symbol v) (w.symbol v)
    (z.symbol_frozenSupported (z.physical_supported hz))
    (w.symbol_frozenSupported (w.physical_supported hw))
  change IsTraceClass ((z.symbol v).operator volume *
    momentumDoubleCommutator _ (positionProjection Ω) * (w.symbol v).operator volume) ∧
    operatorTrace ((z.symbol v).operator volume *
      momentumDoubleCommutator _ (positionProjection Ω) * (w.symbol v).operator volume) = 0
  rw [momentumDoubleCommutator_sandwich]
  exact momentumDoubleCommutator_trace_zero _ hA

theorem radialSquareOperator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    hilbertSchmidtSq (radialSquareOperator Ω v t z w) ≤ ENNReal.ofReal
      (radialDampedSquareConstant T z w * relativeHeatMass Ω hfinite) := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  rw [radialSquareOperator_eq_supported_of_support Ω z w
    (z.physical_supported hz) (w.physical_supported hw)]
  have h := supportedSquarePositionOperator_heat_le Ω hfinite hpos hd
    (z.physical_smooth v) (w.physical_smooth v)
    (z.physical_supported hz) (w.physical_supported hw)
    z.polynomialBound_nonneg w.polynomialBound_nonneg
    (z.physical_control v t) (w.physical_control v t) ht htT hp' e he
  exact h.trans_eq (by congr 1; unfold radialDampedSquareConstant relativeHeatMass; ring)

theorem radialSquareOperator_hilbertSchmidtNorm_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    IsHilbertSchmidt (radialSquareOperator Ω v t z w) ∧
      hilbertSchmidtNorm (radialSquareOperator Ω v t z w) ≤
        Real.sqrt (radialDampedSquareConstant T z w) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have h := radialSquareOperator_heat_le Ω hfinite hpos hd z w hz hw ht htT hp
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact hilbertSchmidtNorm_le_sqrt_product (radialDampedSquareConstant_nonneg T z w)
    (hilbertSchmidtNorm_sq_le_of_bound
      (mul_nonneg (radialDampedSquareConstant_nonneg T z w)
        (relativeHeatMass_nonneg Ω hfinite hpos hd)) h)

theorem radialSquare_projection_trace_le_of_support (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : PhysicalSupported (d := d) 0 t (z.physical v))
    (hw : PhysicalSupported (d := d) 0 t (w.physical v))
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    IsTraceClass (positionProjection Ω * radialSquareOperator Ω v t z w) ∧
      ‖operatorTrace (positionProjection Ω * radialSquareOperator Ω v t z w)‖ ≤
        radialDampedSingleConstant T z w * relativeHeatMass Ω hfinite := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  rw [radialSquareOperator_eq_supported_of_support Ω z w hz hw]
  have h := supportedProfile_projection_trace_heat_le Ω hfinite hpos hd
    (by norm_num : 0 < (1 : ℝ≥0)) (z.physical_smooth v) (w.physical_smooth v) hz hw
    z.polynomialBound_nonneg w.polynomialBound_nonneg
    (z.physical_control v t) (w.physical_control v t) ht htT hp' e he .square
  simpa only [supportedProfileOperator, PositionKernelKind.amplitude, PositionKernelKind.degree,
    mul_one, radialDampedSingleConstant] using h

theorem radialSquareOperator_left_product (Ω : Opens (Point d)) (v t T : ℝ)
    (us : List CompactRadialProfile) (z w : CompactRadialProfile) :
    projectionFreeProduct (us.map (fun u => u.letter (d := d) T v)) *
      radialSquareOperator Ω v t z w =
        radialSquareOperator Ω v t (CompactRadialProfile.withEndpoint us z) w := by
  rw [radialProjectionWord_freeProduct, radialSquareOperator, radialSquareOperator,
    ← mul_assoc, ← mul_assoc, CompactRadialProfile.product_endpoint_operator]

theorem radialSquare_projectionWord_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (us : List CompactRadialProfile) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hs : ∀ u ∈ us, v + u.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    let letters := us.map (fun u => u.letter (d := d) T v)
    let Q := radialSquareOperator Ω v t z w
    IsTraceClass (Q * projectionWord (positionProjection Ω) letters) ∧
      ‖operatorTrace (Q * projectionWord (positionProjection Ω) letters)‖ ≤
        (2 * Real.sqrt (radialDampedSquareConstant T z w) * radialCommutatorBudget T us +
          radialDampedSingleConstant T (CompactRadialProfile.withEndpoint us z) w) *
            relativeHeatMass Ω hfinite := by
  let letters := us.map (fun u => u.letter (d := d) T v)
  let U := projectionFreeProduct letters
  let P := positionProjection Ω
  let Q := radialSquareOperator Ω v t z w
  let z' := CompactRadialProfile.withEndpoint us z
  let Q' := radialSquareOperator Ω v t z' w
  have hQclass : IsTraceClass Q := (radialSquareOperator_trace_zero Ω hfinite z w hz hw).1
  have hQ := radialSquareOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w hz hw ht htT hp
  have hc : ∀ u ∈ letters, ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
    exact y.letter_controlled Ω hfinite hpos hd (hs y hy) ht htT hp
  have hUQ : U * Q = Q' := radialSquareOperator_left_product Ω v t T us z w
  have hetrace : operatorTrace (Q * (P * U)) = operatorTrace (P * Q') := by
    have hs1 := operatorTrace_cyclic (hQclass.comp_right P) U
    have hs2 := operatorTrace_cyclic (hQclass.comp_left U) P
    calc
      _ = operatorTrace (U * (Q * P)) := by
        simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hs1.symm
      _ = operatorTrace (P * (U * Q)) := by
        simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hs2.symm
      _ = _ := by rw [hUQ]
  have hsingle := radialSquare_projection_trace_le_of_support Ω hfinite hpos hd z' w
    (CompactRadialProfile.withEndpoint_supported us z hz) (w.physical_supported hw)
    ht htT hp
  have hnSingle : ‖operatorTrace (Q * (P * U))‖ ≤
      radialDampedSingleConstant T z' w * relativeHeatMass Ω hfinite := by
    rw [hetrace]
    exact hsingle.2
  have h := onePositionFactor_projectionWord_trace_le P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (Real.sqrt_nonneg _) letters hc hQ.1 hQ.2 (hQclass.comp_right (P * U)) hnSingle
  rw [(radialProjectionWord_budgets (d := d) T v us).2.1] at h
  exact h

theorem radialSquare_supportedPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w x y : CompactRadialProfile) (us vs : List RadialPathFactor)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hx : v + x.radius ≤ t) (hy : v + y.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let Q := radialSquareOperator Ω v t z w
    let S := radialDampedOperator Ω v x y τ hτ
    let Y := radialPathOperator Ω v τ hτ us
    let Z := radialPathOperator Ω v τ hτ vs
    IsTraceClass (Q * Y * S * Z) ∧
      ‖operatorTrace (Q * Y * S * Z)‖ ≤
        radialPathBudget τ us * radialPathBudget τ vs *
          Real.sqrt (radialDampedSquareConstant T z w) *
            Real.sqrt (radialDampedSquareConstant T x y) * relativeHeatMass Ω hfinite := by
  have hQ := radialSquareOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w hz hw ht htT hp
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
