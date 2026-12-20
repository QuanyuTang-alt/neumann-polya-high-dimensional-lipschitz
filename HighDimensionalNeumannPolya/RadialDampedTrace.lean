module

public import HighDimensionalNeumannPolya.RadialProjectionWords
public import HighDimensionalNeumannPolya.FixedProductMixedWords

/-!
Actual damped factors with arbitrary compact radial profiles. Profile
products remain compact and smooth. The single-factor trace and both
Hilbert--Schmidt estimates follow from the supported physical estimates.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

namespace CompactRadialProfile

def mul (u w : CompactRadialProfile) : CompactRadialProfile where
  profile x := u.profile x * w.profile x
  smooth := u.smooth.mul w.smooth
  compact := u.compact.mul_right

def withEndpoint (us : List CompactRadialProfile) (z : CompactRadialProfile) :
    CompactRadialProfile :=
  us.foldr mul z

theorem withEndpoint_profile (us : List CompactRadialProfile) (z : CompactRadialProfile)
    (x : ℝ) :
    (us.map (fun u => u.profile x)).prod * z.profile x =
      (withEndpoint us z).profile x := by
  induction us with
  | nil => exact one_mul _
  | cons u us ih =>
    simp only [List.map_cons, List.prod_cons, withEndpoint, List.foldr_cons, mul]
    rw [mul_assoc, ih]
    rfl

variable {d : ℕ}

theorem product_endpoint_symbol (v : ℝ) (us : List CompactRadialProfile)
    (z : CompactRadialProfile) (ξ : Point d) :
    (boundedSymbolProduct (us.map (fun u => u.symbol v))).symbol ξ *
      (z.symbol v).symbol ξ = ((withEndpoint us z).symbol v).symbol ξ := by
  rw [boundedSymbolProduct_symbol]
  simp only [List.map_map, Function.comp_def]
  change (us.map (fun u => (u.profile (shellX d v ξ) : ℂ))).prod *
    (z.profile (shellX d v ξ) : ℂ) = _
  have he := map_list_prod Complex.ofRealHom (us.map (fun u => u.profile (shellX d v ξ)))
  simp only [List.map_map, Function.comp_def] at he
  change (((us.map (fun u => u.profile (shellX d v ξ))).prod : ℝ) : ℂ) =
    (us.map (fun u => (u.profile (shellX d v ξ) : ℂ))).prod at he
  rw [← he, ← Complex.ofReal_mul, withEndpoint_profile]
  rfl

theorem product_endpoint_operator (v : ℝ) (us : List CompactRadialProfile)
    (z : CompactRadialProfile) :
    (boundedSymbolProduct (us.map (fun u => u.symbol (d := d) v))).operator volume *
      (z.symbol v).operator volume = ((withEndpoint us z).symbol v).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  exact product_endpoint_symbol v us z

def physical (u : CompactRadialProfile) (v : ℝ) : Point d → ℝ :=
  radialPhysicalProfile u.profile ((d : ℝ) / 2) v

theorem physical_smooth (u : CompactRadialProfile) (v : ℝ) :
    ContDiff ℝ 1 (u.physical (d := d) v) :=
  contDiff_radialPhysicalProfile (u.smooth.of_le (by norm_num)) _ _

def polynomialBound (u : CompactRadialProfile) : ℝ :=
  (u.bound : ℝ) + 2 * u.derivativeBound

theorem polynomialBound_nonneg (u : CompactRadialProfile) : 0 ≤ u.polynomialBound := by
  unfold polynomialBound
  positivity

theorem physical_control (u : CompactRadialProfile) (v t : ℝ) :
    PhysicalPolynomialControl (d := d) 0 t 1 u.polynomialBound (u.physical v) :=
  radialPhysicalProfile_polynomialControl (u.smooth.of_le (by norm_num))
    u.bound u.derivativeBound u.abs_le_bound u.abs_deriv_le_bound v t

theorem physical_supported (u : CompactRadialProfile) {v t : ℝ}
    (hvt : v + u.radius ≤ t) : PhysicalSupported (d := d) 0 t (u.physical v) :=
  radialPhysicalProfile_supported u.zero_below hvt

theorem physical_symbol_operator (u : CompactRadialProfile) {v t : ℝ}
    (hvt : v + u.radius ≤ t) :
    (supportedPolynomialBoundedSymbol (u.physical_smooth (d := d) v)
      (u.physical_supported hvt)).operator volume = (u.symbol v).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (radialPhysicalProfile u.profile ((d : ℝ) / 2) v (physicalMomentum ξ) : ℂ) = _
  rw [radialPhysicalProfile_physicalMomentum]
  rfl

theorem physical_symbol_operator_of_supported (u : CompactRadialProfile) {v t : ℝ}
    (hs : PhysicalSupported (d := d) 0 t (u.physical v)) :
    (supportedPolynomialBoundedSymbol (u.physical_smooth v) hs).operator volume =
      (u.symbol v).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (radialPhysicalProfile u.profile ((d : ℝ) / 2) v (physicalMomentum ξ) : ℂ) = _
  rw [radialPhysicalProfile_physicalMomentum]
  rfl

theorem withEndpoint_supported (us : List CompactRadialProfile) (z : CompactRadialProfile)
    {v t : ℝ} (hz : v + z.radius ≤ t) :
    PhysicalSupported (d := d) 0 t ((withEndpoint us z).physical v) := by
  intro y hy
  change (withEndpoint us z).profile
    (physicalXSymbol 0 ((d : ℝ) / 2) v y) = 0
  rw [← withEndpoint_profile]
  have hz' := z.physical_supported (d := d) hz y hy
  change z.profile (physicalXSymbol 0 ((d : ℝ) / 2) v y) = 0 at hz'
  rw [hz', mul_zero]

end CompactRadialProfile

variable {d : ℕ}

def radialDampedOperator (Ω : Opens (Point d)) (v : ℝ)
    (z w : CompactRadialProfile) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (z.symbol v).operator volume * dampedPositionOperator Ω τ hτ *
    (w.symbol v).operator volume

def radialDampedSquareConstant (T : ℝ) (z w : CompactRadialProfile) : ℝ :=
  (z.polynomialBound * w.polynomialBound) ^ 2 * frozenOverlapMassBound 0 4 T *
    displacementGaussianHeatConstant (fullWeightExponent 0 / 32) 2

theorem radialDampedSquareConstant_nonneg (T : ℝ) (z w : CompactRadialProfile) :
    0 ≤ radialDampedSquareConstant T z w :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (frozenOverlapMassBound_nonneg _ _ _))
    (displacementGaussianHeatConstant_pos _ _).le

def radialDampedSingleConstant (T : ℝ) (z w : CompactRadialProfile) : ℝ :=
  z.polynomialBound * w.polynomialBound * frozenOverlapMassBound 0 2 T *
    displacementGaussianHeatConstant (fullWeightExponent 0 / 32) 1

theorem radialDampedSingleConstant_nonneg (T : ℝ) (z w : CompactRadialProfile) :
    0 ≤ radialDampedSingleConstant T z w :=
  mul_nonneg (mul_nonneg (mul_nonneg z.polynomialBound_nonneg w.polynomialBound_nonneg)
    (frozenOverlapMassBound_nonneg _ _ _)) (displacementGaussianHeatConstant_pos _ _).le

theorem radialDampedOperator_eq_supported (Ω : Opens (Point d)) (z w : CompactRadialProfile)
    {v t : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    radialDampedOperator Ω v z w τ hτ =
      supportedDampedOperator Ω hτ (z.physical_smooth v) (w.physical_smooth v)
        (z.physical_supported hz) (w.physical_supported hw) := by
  change _ = (supportedPolynomialBoundedSymbol _ _).operator volume *
    (dampedPositionOperator Ω τ hτ * (supportedPolynomialBoundedSymbol _ _).operator volume)
  rw [z.physical_symbol_operator hz, w.physical_symbol_operator hw]
  exact mul_assoc _ _ _

theorem radialDampedOperator_eq_supported_of_support (Ω : Opens (Point d))
    (z w : CompactRadialProfile) {v t : ℝ}
    (hz : PhysicalSupported (d := d) 0 t (z.physical v))
    (hw : PhysicalSupported (d := d) 0 t (w.physical v))
    {τ : ℝ≥0} (hτ : 0 < τ) :
    radialDampedOperator Ω v z w τ hτ =
      supportedDampedOperator Ω hτ (z.physical_smooth v) (w.physical_smooth v) hz hw := by
  change _ = (supportedPolynomialBoundedSymbol _ _).operator volume *
    (dampedPositionOperator Ω τ hτ * (supportedPolynomialBoundedSymbol _ _).operator volume)
  rw [z.physical_symbol_operator_of_supported hz, w.physical_symbol_operator_of_supported hw]
  exact mul_assoc _ _ _

theorem radialDampedOperator_norm_le (Ω : Opens (Point d)) (v : ℝ)
    (z w : CompactRadialProfile) {τ : ℝ≥0} (hτ : 0 < τ) :
    ‖radialDampedOperator Ω v z w τ hτ‖ ≤ (z.bound : ℝ) * (2 / τ) * w.bound := by
  exact ((norm_mul_le _ _).trans
    (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul ((z.symbol v).norm_operator_le volume)
        (norm_dampedPositionOperator_le Ω hτ) (norm_nonneg _) z.bound.coe_nonneg))
      ((w.symbol v).norm_operator_le volume) (norm_nonneg _)
        (mul_nonneg z.bound.coe_nonneg (by positivity))))

theorem radialDampedOperator_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (z w : CompactRadialProfile)
    {v t : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (radialDampedOperator Ω v z w τ hτ) ∧
      operatorTrace (radialDampedOperator Ω v z w τ hτ) = 0 := by
  rw [radialDampedOperator_eq_supported Ω z w hz hw hτ]
  exact supportedDampedOperator_trace_zero Ω hfinite hτ (z.physical_smooth v)
    (w.physical_smooth v) (z.physical_supported hz) (w.physical_supported hw)

theorem radialDampedOperator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    hilbertSchmidtSq (radialDampedOperator Ω v z w τ hτ) ≤
      ENNReal.ofReal (radialDampedSquareConstant T z w * relativeHeatMass Ω hfinite) := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  rw [radialDampedOperator_eq_supported Ω z w hz hw hτ]
  have h := supportedDampedOperator_heat_le Ω hfinite hpos hd hτ
    (z.physical_smooth v) (w.physical_smooth v)
    (z.physical_supported hz) (w.physical_supported hw)
    z.polynomialBound_nonneg w.polynomialBound_nonneg
    (z.physical_control v t) (w.physical_control v t) ht htT hp' e he
  exact h.trans_eq (by congr 1; unfold radialDampedSquareConstant relativeHeatMass; ring)

theorem radialDampedOperator_hilbertSchmidtNorm_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsHilbertSchmidt (radialDampedOperator Ω v z w τ hτ) ∧
      hilbertSchmidtNorm (radialDampedOperator Ω v z w τ hτ) ≤
        Real.sqrt (radialDampedSquareConstant T z w) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have h := radialDampedOperator_heat_le Ω hfinite hpos hd z w hz hw ht htT hp hτ
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact hilbertSchmidtNorm_le_sqrt_product (radialDampedSquareConstant_nonneg T z w)
    (hilbertSchmidtNorm_sq_le_of_bound
      (mul_nonneg (radialDampedSquareConstant_nonneg T z w)
        (relativeHeatMass_nonneg Ω hfinite hpos hd)) h)

theorem radialDampedOperator_left_product (Ω : Opens (Point d)) (v T : ℝ)
    (us : List CompactRadialProfile) (z w : CompactRadialProfile)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    projectionFreeProduct (us.map (fun u => u.letter (d := d) T v)) *
      radialDampedOperator Ω v z w τ hτ =
        radialDampedOperator Ω v (CompactRadialProfile.withEndpoint us z) w τ hτ := by
  rw [radialProjectionWord_freeProduct, radialDampedOperator, radialDampedOperator,
    ← mul_assoc, ← mul_assoc, CompactRadialProfile.product_endpoint_operator]

theorem radialDamped_projection_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (positionProjection Ω * radialDampedOperator Ω v z w τ hτ) ∧
      ‖operatorTrace (positionProjection Ω * radialDampedOperator Ω v z w τ hτ)‖ ≤
        radialDampedSingleConstant T z w * relativeHeatMass Ω hfinite := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  rw [radialDampedOperator_eq_supported Ω z w hz hw hτ]
  have h := singleSupportedDamped_projection_trace Ω hfinite hpos hd hτ
    (z.physical_smooth v) (w.physical_smooth v)
    (z.physical_supported hz) (w.physical_supported hw)
    z.polynomialBound_nonneg w.polynomialBound_nonneg
    (z.physical_control v t) (w.physical_control v t) ht htT hp' e he
  exact ⟨h.1, h.2.2⟩

theorem radialDamped_projection_trace_le_of_support (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : PhysicalSupported (d := d) 0 t (z.physical v))
    (hw : PhysicalSupported (d := d) 0 t (w.physical v))
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (positionProjection Ω * radialDampedOperator Ω v z w τ hτ) ∧
      ‖operatorTrace (positionProjection Ω * radialDampedOperator Ω v z w τ hτ)‖ ≤
        radialDampedSingleConstant T z w * relativeHeatMass Ω hfinite := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  rw [radialDampedOperator_eq_supported_of_support Ω z w hz hw hτ]
  have h := singleSupportedDamped_projection_trace Ω hfinite hpos hd hτ
    (z.physical_smooth v) (w.physical_smooth v) hz hw
    z.polynomialBound_nonneg w.polynomialBound_nonneg
    (z.physical_control v t) (w.physical_control v t) ht htT hp' e he
  exact ⟨h.1, h.2.2⟩

end HighDimensionalNeumannPolya
