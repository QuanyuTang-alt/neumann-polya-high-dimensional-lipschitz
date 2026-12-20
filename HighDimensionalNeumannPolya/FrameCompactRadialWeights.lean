module

public import HighDimensionalNeumannPolya.FrameRadialAngularPairing
public import HighDimensionalNeumannPolya.PhysicalSymbolDerivatives

/-!
Smooth angular weights multiplied by genuine compact radial profiles.
Their ordinary position commutators have uniform heat bounds in every
frame. This estimate is O(B), with no claim of a global O(B/d) bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem angularProfile_lipschitz (ε : ℝ≥0) (r : Point d)
    {a : ℝ × ℝ → ℝ} {L : ℝ≥0} (ha : LipschitzWith L a) :
    LipschitzWith (⟨L * (40 * ε + ‖r‖), by positivity⟩ : ℝ≥0)
      (angularProfile ε r a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  have h := angularProfile_sub_le ε r x y ha
  have hg := physicalRegularization_sub_le ε x y
  have hi := norm_inner_le_norm (𝕜 := ℝ) (x - y) r
  rw [Real.norm_eq_abs] at hi
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add hg hi) L.coe_nonneg).trans_eq
    (by change _ = (L * (40 * ε + ‖r‖)) * ‖x - y‖; ring))

def framePhysicalAngular (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (U : OrthogonalFrame d)
    (y : Point d) : ℝ :=
  angularProfile ε r a (frameIsometry U y)

theorem framePhysicalAngular_lipschitz (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0} (ha : LipschitzWith L a)
    (U : OrthogonalFrame d) :
    LipschitzWith (⟨L * (40 * ε + ‖r‖), by positivity⟩ : ℝ≥0)
      (framePhysicalAngular ε r a U) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (angularProfile_lipschitz ε r ha).dist_le_mul
    (frameIsometry U x) (frameIsometry U y)
  rw [(frameIsometry U).isometry.dist_eq] at h
  exact h

theorem contDiff_framePhysicalAngular (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (ha : ContDiff ℝ 1 a)
    (U : OrthogonalFrame d) : ContDiff ℝ 1 (framePhysicalAngular ε r a U) :=
  (contDiff_angularProfile ε r ha).comp (frameIsometry U).toContinuousLinearMap.contDiff

def frameAngularControlConstant (ε L : ℝ≥0)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) : ℝ :=
  ‖a‖ + 42 * L * ε

theorem frameAngularControlConstant_nonneg (ε L : ℝ≥0)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    0 ≤ frameAngularControlConstant ε L a := by
  unfold frameAngularControlConstant
  positivity

theorem framePhysicalAngular_polynomialControl (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0} (ha : LipschitzWith L a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (U : OrthogonalFrame d) (t : ℝ) :
    PhysicalPolynomialControl 0 t 0 (frameAngularControlConstant ε L a)
      (framePhysicalAngular ε r a U) := by
  intro e he ξ _
  simp only [pow_zero, mul_one]
  constructor
  · exact (show |framePhysicalAngular ε r a U (physicalMomentum ξ)| ≤ ‖a‖ by
      exact a.norm_coe_le_norm _).trans
        (le_add_of_nonneg_right (by positivity : 0 ≤ 42 * (L : ℝ) * ε))
  · have hdir := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (framePhysicalAngular ε r a U) (physicalMomentum ξ)) e
    rw [he, mul_one, Real.norm_eq_abs] at hdir
    have hn := norm_fderiv_le_of_lipschitz ℝ (framePhysicalAngular_lipschitz ε r a ha U)
      (x₀ := physicalMomentum ξ)
    have hrn := norm_translation_le ε r hr
    have hc : L * (40 * ε + ‖r‖) ≤ 42 * (L : ℝ) * ε := by
      nlinarith only [mul_le_mul_of_nonneg_left hrn L.coe_nonneg]
    exact (hdir.trans hn).trans (hc.trans (le_add_of_nonneg_left (norm_nonneg a)))

structure SmoothAngularRadialWeight where
  radial : CompactRadialProfile
  angular : BoundedContinuousFunction (ℝ × ℝ) ℝ
  smooth : ContDiff ℝ 1 angular
  lipschitzConstant : ℝ≥0
  lipschitz : LipschitzWith lipschitzConstant angular

namespace SmoothAngularRadialWeight

def physical (w : SmoothAngularRadialWeight) (ε : ℝ≥0) (r : Point d)
    (v : ℝ) (U : OrthogonalFrame d) (y : Point d) : ℝ :=
  radialPhysicalProfile w.radial.profile ((d : ℝ) / 2) v y *
    framePhysicalAngular ε r w.angular U y

def symbol (w : SmoothAngularRadialWeight) (ε : ℝ≥0) (r : Point d)
    (v : ℝ) (U : OrthogonalFrame d) : BoundedSymbol (Point d) :=
  boundedSymbolMul (w.radial.symbol v) (frameAngularSymbol ε r w.angular U)

def bound (w : SmoothAngularRadialWeight) : ℝ≥0 :=
  w.radial.bound * ⟨‖w.angular‖, norm_nonneg _⟩

def controlConstant (w : SmoothAngularRadialWeight) (ε : ℝ≥0) : ℝ :=
  2 * ((w.radial.bound : ℝ) + 2 * w.radial.derivativeBound) *
    frameAngularControlConstant ε w.lipschitzConstant w.angular

theorem controlConstant_nonneg (w : SmoothAngularRadialWeight) (ε : ℝ≥0) :
    0 ≤ w.controlConstant ε := by
  exact mul_nonneg (by positivity)
    (frameAngularControlConstant_nonneg ε w.lipschitzConstant w.angular)

def heatConstant (w : SmoothAngularRadialWeight) (ε : ℝ≥0) (T : ℝ) : ℝ :=
  (6 + 4 / tailHeatDeficit 1) * supportedPolynomialMassBound 0 1 (w.controlConstant ε) T

theorem heatConstant_nonneg (w : SmoothAngularRadialWeight) (ε : ℝ≥0) (T : ℝ) :
    0 ≤ w.heatConstant ε T :=
  mul_nonneg (by
    have h := tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)
    positivity) (supportedPolynomialMassBound_nonneg 0 1 _ T)

def commutatorBound (w : SmoothAngularRadialWeight) (ε : ℝ≥0) (T : ℝ) : ℝ≥0 :=
  ⟨Real.sqrt (w.heatConstant ε T), Real.sqrt_nonneg _⟩

def letter (w : SmoothAngularRadialWeight) (ε : ℝ≥0) (r : Point d)
    (v T : ℝ) (U : OrthogonalFrame d) : ProjectionLetter (FreeL2 d) :=
  symbolProjectionLetter (w.symbol ε r v U) (w.commutatorBound ε T)

theorem physical_contDiff (w : SmoothAngularRadialWeight) (ε : ℝ≥0) (r : Point d)
    (v : ℝ) (U : OrthogonalFrame d) : ContDiff ℝ 1 (w.physical ε r v U) :=
  (contDiff_radialPhysicalProfile (w.radial.smooth.of_le (by norm_num)) _ _).mul
    (contDiff_framePhysicalAngular ε r w.angular w.smooth U)

theorem physical_supported (w : SmoothAngularRadialWeight) (ε : ℝ≥0) (r : Point d)
    {v t : ℝ} (hvt : v + w.radial.radius ≤ t) (U : OrthogonalFrame d) :
    PhysicalSupported 0 t (w.physical ε r v U) := by
  intro y hy
  unfold physical
  rw [radialPhysicalProfile_supported (w.radial.zero_below) hvt y hy, zero_mul]

theorem physical_polynomialControl (w : SmoothAngularRadialWeight) (ε : ℝ≥0)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (v t : ℝ) (U : OrthogonalFrame d) :
    PhysicalPolynomialControl 0 t 1 (w.controlConstant ε) (w.physical ε r v U) := by
  have h := (radialPhysicalProfile_polynomialControl
    (w.radial.smooth.of_le (by norm_num)) w.radial.bound w.radial.derivativeBound
      w.radial.abs_le_bound w.radial.abs_deriv_le_bound v t).mul
    (contDiff_radialPhysicalProfile (w.radial.smooth.of_le (by norm_num)) _ _)
    (contDiff_framePhysicalAngular ε r w.angular w.smooth U)
    (by positivity)
    (frameAngularControlConstant_nonneg ε w.lipschitzConstant w.angular)
    (framePhysicalAngular_polynomialControl ε r w.angular w.lipschitz hr U t)
  exact h

theorem symbol_eq_physical (w : SmoothAngularRadialWeight) (ε : ℝ≥0)
    (r : Point d) (v : ℝ) (U : OrthogonalFrame d) (ξ : Point d) :
    (w.symbol ε r v U).symbol ξ = (w.physical ε r v U (physicalMomentum ξ) : ℂ) := by
  unfold symbol boundedSymbolMul physical
  rw [radialPhysicalProfile_physicalMomentum]
  exact (Complex.ofReal_mul _ _).symm

theorem symbol_supported (w : SmoothAngularRadialWeight) (ε : ℝ≥0)
    (r : Point d) {v t : ℝ} (hvt : v + w.radial.radius ≤ t) (U : OrthogonalFrame d) :
    ∀ ξ : Point d, shellX d t ξ < 0 → (w.symbol ε r v U).symbol ξ = 0 := by
  intro ξ hξ
  change (w.radial.symbol v).symbol ξ * _ = 0
  rw [w.radial.symbol_supported hvt ξ hξ, zero_mul]

theorem symbol_commutator_heat_le (w : SmoothAngularRadialWeight) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {v t T : ℝ} (hvt : v + w.radial.radius ≤ t) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * |t| ≤ (d : ℝ) / 2) (U : OrthogonalFrame d) :
    hilbertSchmidtSq (positionCommutator Ω (w.symbol ε r v U)) ≤
      ENNReal.ofReal (w.heatConstant ε T * relativeHeatMass Ω hfinite) := by
  have hf := w.physical_contDiff ε r v U
  have hs := w.physical_supported ε r hvt U
  have hp' : 2 * (|t| + 40 * (0 : ℝ≥0) + 1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤
      (d : ℝ) / 2 := by simpa using hp
  have h := hs.commutator_heat_le Ω hfinite hpos hd hf (w.controlConstant_nonneg ε)
    (w.physical_polynomialControl ε r hr v t U) ht htT hp'
  have he : (w.symbol ε r v U).operator volume =
      (supportedPolynomialBoundedSymbol hf hs).operator volume :=
    BoundedSymbol.operator_eq_of_symbol_eq _ _ _ (w.symbol_eq_physical ε r v U)
  unfold positionCommutator
  rw [he]
  exact h.trans_eq (by congr 1; unfold heatConstant relativeHeatMass; ring)

theorem letter_controlled (w : SmoothAngularRadialWeight) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {v t T : ℝ} (hvt : v + w.radial.radius ≤ t) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * |t| ≤ (d : ℝ) / 2) (U : OrthogonalFrame d) :
    ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
      (w.letter ε r v T U) := by
  apply symbolProjectionLetter_controlled Ω (relativeHeatMass_nonneg Ω hfinite hpos hd)
  change hilbertSchmidtSq (positionCommutator Ω (w.symbol ε r v U)) ≤
    ENNReal.ofReal (Real.sqrt (w.heatConstant ε T) ^ 2 * relativeHeatMass Ω hfinite)
  rw [Real.sq_sqrt (w.heatConstant_nonneg ε T)]
  exact w.symbol_commutator_heat_le Ω hfinite hpos hd ε r hr hvt ht htT hp U

theorem symbol_weaklyMeasurable (w : SmoothAngularRadialWeight) (ε : ℝ≥0)
    (r : Point d) (v : ℝ) :
    WeaklyMeasurableOperators (fun U : OrthogonalFrame d =>
      (w.symbol ε r v U).operator volume) := by
  simp only [symbol, boundedSymbolMul_operator]
  exact (WeaklyMeasurableOperators.const _).mul
    (weaklyMeasurable_frameAngularSymbol ε r w.angular)

end SmoothAngularRadialWeight

end HighDimensionalNeumannPolya
