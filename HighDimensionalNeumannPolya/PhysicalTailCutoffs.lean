module

public import HighDimensionalNeumannPolya.PhysicalTailSupport

/-!
Smooth high-X and high-g cutoffs of the literal supported symbols.
Value and derivative envelopes have constants independent of the cutoff
threshold. No tail moment or commutator estimate is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalHighMark (b : Point d → ℝ) (H : ℝ) (y : Point d) : ℝ :=
  Real.smoothTransition (b y - H)

theorem contDiff_physicalHighMark {b : Point d → ℝ} (hb : ContDiff ℝ 1 b) (H : ℝ) :
    ContDiff ℝ 1 (physicalHighMark b H) :=
  (Real.smoothTransition.contDiff (n := 1)).comp (hb.sub contDiff_const)

theorem physicalHighMark_lowerSupported (b : Point d → ℝ) (H : ℝ) :
    PhysicalLowerSupported b H (physicalHighMark b H) := by
  intro y hy
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le)

theorem PhysicalLowerSupported.mul_left {b f : Point d → ℝ} {H : ℝ}
    (hs : PhysicalLowerSupported b H f) (g : Point d → ℝ) :
    PhysicalLowerSupported b H (fun y => g y * f y) := by
  intro y hy
  change g y * f y = 0
  rw [hs y hy, mul_zero]

theorem PhysicalSupported.mul_right {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hs : PhysicalSupported ε t f) (g : Point d → ℝ) :
    PhysicalSupported ε t (fun y => f y * g y) := by
  intro y hy
  change f y * g y = 0
  rw [hs y hy, zero_mul]

theorem PhysicalPolynomialControl.highMark {ε : ℝ≥0} {t D : ℝ} {N : ℕ}
    {b : Point d → ℝ} (hb : ContDiff ℝ 1 b) (hD : 0 ≤ D)
    (hc : PhysicalPolynomialControl ε t N D b) (H : ℝ) :
    PhysicalPolynomialControl ε t N (1 + FrozenTrial.transitionDerivativeBound * D)
      (physicalHighMark b H) := by
  intro e he ξ hx
  have hB : 1 ≤ endpointPolynomialBase ε e ξ ^ N :=
    one_le_pow₀ (endpointPolynomialBase_one_le ε e ξ)
  have hBN : 0 ≤ endpointPolynomialBase ε e ξ ^ N :=
    pow_nonneg (endpointPolynomialBase_nonneg ε e ξ) N
  have hK : 0 ≤ FrozenTrial.transitionDerivativeBound :=
    FrozenTrial.transitionDerivativeBound_pos.le
  constructor
  · change |Real.smoothTransition (b (physicalMomentum ξ) - H)| ≤ _
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans (hB.trans
      (by nlinarith only [mul_nonneg (mul_nonneg hK hD) hBN]))
  · have hd := (hb.differentiable (by norm_num) (physicalMomentum ξ)).hasFDerivAt.sub_const H
    have hm := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable
      (by norm_num) (b (physicalMomentum ξ) - H)).hasDerivAt.comp_hasFDerivAt
        (physicalMomentum ξ) hd
    change HasFDerivAt (physicalHighMark b H) _ (physicalMomentum ξ) at hm
    rw [hm.fderiv]
    simp only [smul_apply, smul_eq_mul, abs_mul]
    have h := mul_le_mul
      (show |deriv Real.smoothTransition (b (physicalMomentum ξ) - H)| ≤
        FrozenTrial.transitionDerivativeBound from
          (by simpa only [Real.norm_eq_abs] using FrozenTrial.norm_deriv_smoothTransition_le _))
      (hc e he ξ hx).2 (abs_nonneg _) hK
    exact h.trans (by nlinarith only [hBN])

theorem physicalPolynomialControl_regularization (ε : ℝ≥0) (t : ℝ) :
    PhysicalPolynomialControl (d := d) ε t 1 (1 + 40 * ε) (physicalRegularization ε) := by
  intro e he ξ _
  have hB := endpointPolynomialBase_one_le ε e ξ
  have hBN := endpointPolynomialBase_nonneg ε e ξ
  have hg : regularization ε ξ ≤ endpointPolynomialBase ε e ξ := by
    unfold endpointPolynomialBase
    linarith only [abs_nonneg (shellX d 0 ξ), abs_nonneg ⟪physicalMomentum ξ, e⟫_ℝ]
  simp only [pow_one]
  constructor
  · rw [physicalRegularization_physicalMomentum, abs_of_nonneg (regularization_nonneg ε ξ)]
    exact hg.trans (by nlinarith only [mul_nonneg (by positivity : 0 ≤ 40 * (ε : ℝ)) hBN])
  · exact (physicalRegularization_direction_le ε _ e he).trans (by
      have h := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 40 * (ε : ℝ))
      nlinarith only [h, hBN])

def highXMarkConstant (ε : ℝ≥0) (T : ℝ) : ℝ :=
  1 + FrozenTrial.transitionDerivativeBound * (1 + T + (40 * ε + 2))

def highGMarkConstant (ε : ℝ≥0) : ℝ :=
  1 + FrozenTrial.transitionDerivativeBound * (1 + 40 * ε)

theorem highXMarkConstant_nonneg (ε : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ highXMarkConstant ε T := by
  unfold highXMarkConstant
  have hK := FrozenTrial.transitionDerivativeBound_pos
  positivity

theorem highGMarkConstant_nonneg (ε : ℝ≥0) : 0 ≤ highGMarkConstant ε := by
  unfold highGMarkConstant
  have hK := FrozenTrial.transitionDerivativeBound_pos
  positivity

def physicalHighXCutoff (ε : ℝ≥0) (t R : ℝ) (f : Point d → ℝ) (y : Point d) : ℝ :=
  f y * physicalHighMark (physicalXSymbol ε ((d : ℝ) / 2) t) (R / 2) y

def physicalHighGCutoff (ε : ℝ≥0) (G : ℝ) (f : Point d → ℝ) (y : Point d) : ℝ :=
  f y * physicalHighMark (physicalRegularization ε) (G / 2) y

theorem contDiff_physicalHighXCutoff {ε : ℝ≥0} (t R : ℝ) {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (physicalHighXCutoff ε t R f) :=
  hf.mul (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) _)

theorem contDiff_physicalHighGCutoff {ε : ℝ≥0} (G : ℝ) {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (physicalHighGCutoff ε G f) :=
  hf.mul (contDiff_physicalHighMark (contDiff_physicalRegularization ε) _)

theorem PhysicalSupported.highXCutoff {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hs : PhysicalSupported ε t f) (R : ℝ) :
    PhysicalSupported ε t (physicalHighXCutoff ε t R f) :=
  hs.mul_right _

theorem PhysicalSupported.highGCutoff {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hs : PhysicalSupported ε t f) (G : ℝ) :
    PhysicalSupported ε t (physicalHighGCutoff ε G f) :=
  hs.mul_right _

theorem physicalHighXCutoff_lowerSupported (ε : ℝ≥0) (t R : ℝ) (f : Point d → ℝ) :
    PhysicalLowerSupported (physicalXSymbol ε ((d : ℝ) / 2) t) (R / 2)
      (physicalHighXCutoff ε t R f) :=
  (physicalHighMark_lowerSupported _ _).mul_left f

theorem physicalHighGCutoff_lowerSupported (ε : ℝ≥0) (G : ℝ) (f : Point d → ℝ) :
    PhysicalLowerSupported (physicalRegularization ε) (G / 2) (physicalHighGCutoff ε G f) :=
  (physicalHighMark_lowerSupported _ _).mul_left f

theorem PhysicalPolynomialControl.highXCutoff {ε : ℝ≥0} {t T C : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C)
    (hc : PhysicalPolynomialControl ε t N C f) (hT : 0 ≤ T) (htT : t ≤ T) (R : ℝ) :
    PhysicalPolynomialControl ε t (N + 1) (2 * C * highXMarkConstant ε T)
      (physicalHighXCutoff ε t R f) := by
  exact hc.mul hf (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) _)
    hC (highXMarkConstant_nonneg ε hT)
    ((physicalPolynomialControl_X ε hT htT).highMark
      (contDiff_physicalXSymbol ε _ t) (by positivity) _)

theorem PhysicalPolynomialControl.highGCutoff {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C)
    (hc : PhysicalPolynomialControl ε t N C f) (G : ℝ) :
    PhysicalPolynomialControl ε t (N + 1) (2 * C * highGMarkConstant ε)
      (physicalHighGCutoff ε G f) := by
  exact hc.mul hf (contDiff_physicalHighMark (contDiff_physicalRegularization ε) _)
    hC (highGMarkConstant_nonneg ε)
    ((physicalPolynomialControl_regularization ε t).highMark
      (contDiff_physicalRegularization ε) (by positivity) _)

theorem physicalHighXCutoffCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {ε : ℝ≥0} {t T C : ℝ} {N : ℕ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f) (hC : 0 ≤ C)
    (hc : PhysicalPolynomialControl ε t N C f) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) (R : ℝ) :
    hilbertSchmidtSq (positionCommutator Ω (supportedPolynomialBoundedSymbol
      (contDiff_physicalHighXCutoff t R hf) (hs.highXCutoff R))) ≤
        ENNReal.ofReal (Real.exp (-fullWeightExponent ε * R / 4) *
          ((6 + 4 / tailHeatDeficit 1) *
            supportedPolynomialMassBound ε (N + 1) (2 * C * highXMarkConstant ε T) T) *
              domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
                normalizedHeatLoss Ω hfinite (1 / 4)) := by
  have hT : 0 ≤ T := ht.trans htT
  have h := (hs.highXCutoff R).commutator_highX_heat_le Ω hfinite hpos hd
    (contDiff_physicalHighXCutoff t R hf) (physicalHighXCutoff_lowerSupported ε t R f)
    (by exact mul_nonneg (mul_nonneg (by norm_num) hC) (highXMarkConstant_nonneg ε hT))
    (hc.highXCutoff hf hC hT htT R) ht htT hp
  exact h.trans_eq (by congr 1; rw [show -fullWeightExponent ε * (R / 2) / 2 =
    -fullWeightExponent ε * R / 4 by ring])

theorem physicalHighGCutoffCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {ε : ℝ≥0} {t T C : ℝ} {N : ℕ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f) (hC : 0 ≤ C)
    (hc : PhysicalPolynomialControl ε t N C f) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    {G : ℝ} (hG : 0 ≤ G) :
    hilbertSchmidtSq (positionCommutator Ω (supportedPolynomialBoundedSymbol
      (contDiff_physicalHighGCutoff G hf) (hs.highGCutoff G))) ≤
        ENNReal.ofReal (Real.exp (-fullWeightExponent ε * G ^ 2 / 8) *
          ((6 + 4 / tailHeatDeficit 1) *
            supportedPolynomialMassBound ε (N + 1) (2 * C * highGMarkConstant ε) T) *
              domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
                normalizedHeatLoss Ω hfinite (1 / 4)) := by
  have h := (hs.highGCutoff G).commutator_highG_heat_le Ω hfinite hpos hd
    (contDiff_physicalHighGCutoff G hf) (physicalHighGCutoff_lowerSupported ε G f)
    (div_nonneg hG (by norm_num))
    (by exact mul_nonneg (mul_nonneg (by norm_num) hC) (highGMarkConstant_nonneg ε))
    (hc.highGCutoff hf hC G) ht htT hp
  exact h.trans_eq (by congr 1; rw [show -fullWeightExponent ε * (G / 2) ^ 2 / 2 =
    -fullWeightExponent ε * G ^ 2 / 8 by ring])

end HighDimensionalNeumannPolya
