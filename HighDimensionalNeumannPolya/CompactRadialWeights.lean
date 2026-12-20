module

public import HighDimensionalNeumannPolya.SupportedAngularProjectionTrace

/-!
The source's radial weights u(s+v), with a common compact support
envelope. Value and derivative bounds are fixed scalar profile bounds;
all operator estimates below are derived for the actual multipliers.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def radialPhysicalProfile (u : ℝ → ℝ) (p v : ℝ) (y : Point d) : ℝ :=
  u (physicalXSymbol 0 p v y)

def radialWeightSymbol (u : ℝ → ℝ) (hu : Measurable u) (b : ℝ≥0)
    (hb : ∀ x, |u x| ≤ b) (v : ℝ) : BoundedSymbol (Point d) where
  symbol ξ := u (shellX d v ξ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (hu.comp (continuous_shellX d v).measurable)
  bound := b
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hb _

theorem contDiff_radialPhysicalProfile {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (p v : ℝ) :
    ContDiff ℝ 1 (radialPhysicalProfile (d := d) u p v) :=
  hu.comp (contDiff_physicalXSymbol 0 p v)

theorem radialPhysicalProfile_physicalMomentum (u : ℝ → ℝ) (v : ℝ) (ξ : Point d) :
    radialPhysicalProfile u ((d : ℝ) / 2) v (physicalMomentum ξ) = u (shellX d v ξ) := by
  rw [radialPhysicalProfile, physicalXSymbol_physicalMomentum, frozenXSymbol_zero_eq_shellX]

theorem radialPhysicalProfile_supported {u : ℝ → ℝ} {R v t : ℝ}
    (hz : ∀ x, x < -R → u x = 0) (hvt : v + R ≤ t) :
    PhysicalSupported (d := d) 0 t (radialPhysicalProfile u ((d : ℝ) / 2) v) := by
  intro y hy
  apply hz
  have he : physicalXSymbol (d := d) 0 ((d : ℝ) / 2) v y =
      physicalXSymbol 0 ((d : ℝ) / 2) t y + v - t := by
    unfold physicalXSymbol
    ring
  rw [he]
  linarith only [hy, hvt]

theorem radialWeightSymbol_supported {u : ℝ → ℝ} (hu : Measurable u) (b : ℝ≥0)
    (hb : ∀ x, |u x| ≤ b) {R v t : ℝ}
    (hz : ∀ x, x < -R → u x = 0) (hvt : v + R ≤ t) :
    ∀ ξ : Point d, shellX d t ξ < 0 → (radialWeightSymbol u hu b hb v).symbol ξ = 0 := by
  intro ξ hξ
  change (u (shellX d v ξ) : ℂ) = 0
  rw [hz _ (by
    have he : shellX d v ξ = shellX d t ξ + v - t := by unfold shellX; ring
    rw [he]
    linarith only [hξ, hvt]), Complex.ofReal_zero]

theorem radialPhysicalProfile_polynomialControl {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (b D : ℝ≥0) (hb : ∀ x, |u x| ≤ b)
    (hD : ∀ x, |deriv u x| ≤ D) (v t : ℝ) :
    PhysicalPolynomialControl (d := d) 0 t 1 ((b : ℝ) + 2 * D)
      (radialPhysicalProfile u ((d : ℝ) / 2) v) := by
  intro e he ξ _
  have hbase := endpointPolynomialBase_one_le (d := d) 0 e ξ
  have hcoord : |⟪physicalMomentum ξ, e⟫_ℝ| ≤ endpointPolynomialBase 0 e ξ := by
    unfold endpointPolynomialBase
    linarith only [abs_nonneg (shellX d 0 ξ), regularization_nonneg 0 ξ]
  have hval := hb (physicalXSymbol 0 ((d : ℝ) / 2) v (physicalMomentum ξ))
  have hX := ((contDiff_physicalXSymbol 0 ((d : ℝ) / 2) v (n := 1)).differentiable
    (by norm_num) (physicalMomentum ξ)).hasFDerivAt
  have hchain := ((hu.differentiable (by norm_num)
    (physicalXSymbol 0 ((d : ℝ) / 2) v (physicalMomentum ξ))).hasDerivAt).comp_hasFDerivAt
      (physicalMomentum ξ) hX
  change HasFDerivAt (radialPhysicalProfile u ((d : ℝ) / 2) v) _ (physicalMomentum ξ) at hchain
  have hder : |fderiv ℝ (radialPhysicalProfile u ((d : ℝ) / 2) v) (physicalMomentum ξ) e| ≤
      2 * (D : ℝ) * |⟪physicalMomentum ξ, e⟫_ℝ| := by
    rw [hchain.fderiv, smul_apply, smul_eq_mul, abs_mul]
    have hx := physicalXSymbol_direction_le (d := d) 0 ((d : ℝ) / 2) v
      (physicalMomentum ξ) e he
    simp only [NNReal.coe_zero, mul_zero, zero_add] at hx
    exact (mul_le_mul (hD _) hx (abs_nonneg _) D.coe_nonneg).trans_eq (by ring)
  rw [pow_one]
  constructor
  · exact hval.trans (by
      have hm := mul_le_mul_of_nonneg_left hbase b.coe_nonneg
      have hnon := mul_nonneg (by positivity : 0 ≤ 2 * (D : ℝ))
        (endpointPolynomialBase_nonneg 0 e ξ)
      nlinarith only [hm, hnon])
  · exact hder.trans (by
      have hm := mul_le_mul_of_nonneg_left hcoord (by positivity : 0 ≤ 2 * (D : ℝ))
      have hnon := mul_nonneg b.coe_nonneg (endpointPolynomialBase_nonneg 0 e ξ)
      nlinarith only [hm, hnon])

def radialCommutatorHeatConstant (b D : ℝ≥0) (T : ℝ) : ℝ :=
  (6 + 4 / tailHeatDeficit 1) * supportedPolynomialMassBound 0 1 ((b : ℝ) + 2 * D) T

theorem radialCommutatorHeatConstant_nonneg (b D : ℝ≥0) (T : ℝ) :
    0 ≤ radialCommutatorHeatConstant b D T := by
  have hh : 0 < tailHeatDeficit 1 := tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)
  exact mul_nonneg (by positivity)
    (supportedPolynomialMassBound_nonneg 0 1 ((b : ℝ) + 2 * D) T)

theorem radialWeightSymbol_commutator_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (b D : ℝ≥0)
    (hb : ∀ x, |u x| ≤ b) (hD : ∀ x, |deriv u x| ≤ D)
    {R v t T : ℝ} (hz : ∀ x, x < -R → u x = 0) (hvt : v + R ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    hilbertSchmidtSq (positionCommutator Ω (radialWeightSymbol u hu.continuous.measurable b hb v)) ≤
      ENNReal.ofReal (radialCommutatorHeatConstant b D T * relativeHeatMass Ω hfinite) := by
  have hf := contDiff_radialPhysicalProfile (d := d) hu ((d : ℝ) / 2) v
  have hs := radialPhysicalProfile_supported (d := d) hz hvt
  have hc := radialPhysicalProfile_polynomialControl (d := d) hu b D hb hD v t
  have hp' : 2 * (|t| + 40 * (0 : ℝ≥0) + 1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    simpa only [NNReal.coe_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using hp
  have h := hs.commutator_heat_le Ω hfinite hpos hd hf (by positivity) hc ht htT hp'
  have he : (radialWeightSymbol u hu.continuous.measurable b hb v).operator volume =
      (supportedPolynomialBoundedSymbol hf hs).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    change (u (shellX d v ξ) : ℂ) = (radialPhysicalProfile u ((d : ℝ) / 2) v
      (physicalMomentum ξ) : ℂ)
    rw [radialPhysicalProfile_physicalMomentum]
  have hcomm : positionCommutator Ω (radialWeightSymbol u hu.continuous.measurable b hb v) =
      positionCommutator Ω (supportedPolynomialBoundedSymbol hf hs) := by
    unfold positionCommutator
    rw [he]
  rw [hcomm]
  exact h.trans_eq (by congr 1; unfold radialCommutatorHeatConstant relativeHeatMass; ring)

theorem radialProjectionEdge_average_trace_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (ε : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {u w : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w)
    (bu Du bw Dw : ℝ≥0)
    (hbu : ∀ x, |u x| ≤ bu) (hDu : ∀ x, |deriv u x| ≤ Du)
    (hbw : ∀ x, |w x| ≤ bw) (hDw : ∀ x, |deriv w x| ≤ Dw)
    {R v t T : ℝ}
    (hzu : ∀ x, x < -R → u x = 0) (hzw : ∀ x, x < -R → w x = 0)
    (hvt : v + R ≤ t) (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    let m := radialWeightSymbol (d := d) u hu.continuous.measurable bu hbu v
    let n := radialWeightSymbol (d := d) w hw.continuous.measurable bw hbw v
    let Z := fun U : OrthogonalFrame d => m.operator volume *
      multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω) *
        n.operator volume * positionProjection Ω
    (∀ U, IsTraceClass (Z U)) ∧
      Integrable (fun U => operatorTrace (Z U)) (frameAverage d) ∧
      (∫ U, ‖operatorTrace (Z U)‖ ∂frameAverage d) ≤
        ((bu : ℝ) * Real.sqrt (radialCommutatorHeatConstant bw Dw T) +
          (bw : ℝ) * Real.sqrt (radialCommutatorHeatConstant bu Du T)) *
            Real.sqrt (angularEdgeHeatConstant ε 0 L 1 1 T 1) *
              relativeHeatMass Ω hfinite / (2 * Real.sqrt d) := by
  let m := radialWeightSymbol (d := d) u hu.continuous.measurable bu hbu v
  let n := radialWeightSymbol (d := d) w hw.continuous.measurable bw hbw v
  let Cu : ℝ≥0 := ⟨Real.sqrt (radialCommutatorHeatConstant bu Du T), Real.sqrt_nonneg _⟩
  let Cw : ℝ≥0 := ⟨Real.sqrt (radialCommutatorHeatConstant bw Dw T), Real.sqrt_nonneg _⟩
  have hCu : (Cu : ℝ) ^ 2 = radialCommutatorHeatConstant bu Du T :=
    Real.sq_sqrt (radialCommutatorHeatConstant_nonneg bu Du T)
  have hCw : (Cw : ℝ) ^ 2 = radialCommutatorHeatConstant bw Dw T :=
    Real.sq_sqrt (radialCommutatorHeatConstant_nonneg bw Dw T)
  have hcm : hilbertSchmidtSq (positionCommutator Ω m) ≤
      ENNReal.ofReal ((Cu : ℝ) ^ 2 * relativeHeatMass Ω hfinite) := by
    rw [hCu]
    exact radialWeightSymbol_commutator_heat_le Ω hfinite hpos hd hu bu Du hbu hDu
      hzu hvt ht htT hp
  have hcn : hilbertSchmidtSq (positionCommutator Ω n) ≤
      ENNReal.ofReal ((Cw : ℝ) ^ 2 * relativeHeatMass Ω hfinite) := by
    rw [hCw]
    exact radialWeightSymbol_commutator_heat_le Ω hfinite hpos hd hw bw Dw hbw hDw
      hzw hvt ht htT hp
  exact supportedProjectionEdge_average_trace_le Ω hfinite hpos hd ε r a ha hr ht htT hp m n
    (radialWeightSymbol_supported hu.continuous.measurable bu hbu hzu hvt)
    (radialWeightSymbol_supported hw.continuous.measurable bw hbw hzw hvt) hcm hcn

end HighDimensionalNeumannPolya
