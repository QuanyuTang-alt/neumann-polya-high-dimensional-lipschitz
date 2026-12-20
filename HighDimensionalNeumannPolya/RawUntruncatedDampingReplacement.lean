module

public import HighDimensionalNeumannPolya.RawOperatorDefectTail
public import HighDimensionalNeumannPolya.RawConvexWeightedProfileTrace
public import HighDimensionalNeumannPolya.SmoothDampingTraceControl

/-!
The literal full raw squared-position numerator, its damping error,
and smooth trace replacement. All constants precede dimension and damping.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def rawUntruncatedSquareNumerator (Ω : Opens (Point d)) {a : ℝ} (ha : 0 < a) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  let w (z : FixedProductPowers) := (rawUntruncatedCoefficient ha z).operator volume
  threeWeightNumerator (positionProjection Ω) (w fixedLowXRootPowers)
    (w fixedLowXXRootPowers) (w fixedLowXSquarePowers)
    (rawConvexProfileOperator Ω ha 0 0 ⟨fixedLowXRootPowers, 0, 0⟩
      ⟨fixedLowXRootPowers, 0, 0⟩ 1 (by norm_num) .square)

theorem rawUntruncatedNumerator_selfAdjoint (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (τ : ℝ≥0) (hτ : 0 < τ) :
    IsSelfAdjoint (rawUntruncatedNumerator Ω ha τ hτ) := by
  rw [← rawRetainedNumerator_stationary Ω ha (le_refl ((d : ℝ) / 2)),
    ← rawConvexDampedNumerator_zero]
  exact rawConvexDampedNumerator_selfAdjoint Ω ha _ τ hτ 0

theorem rawUntruncatedReference_selfAdjoint {a : ℝ} (ha : 0 < a) :
    IsSelfAdjoint (rawUntruncatedReference (d := d) ha) := by
  rw [← rawRetainedReference_stationary ha (le_refl ((d : ℝ) / 2)),
    ← (rawConvexReference_endpoints (d := d) ha ((d : ℝ) / 2)).1]
  exact rawConvexReference_selfAdjoint ha _ 0

theorem rawUntruncatedNumerator_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a : ℝ}
    (ha : 0 < a) (τ : ℝ≥0) (hτ : 0 < τ) :
    IsHilbertSchmidt (rawUntruncatedNumerator Ω ha τ hτ) := by
  rw [← rawRetainedNumerator_stationary Ω ha (le_refl ((d : ℝ) / 2)),
    ← rawConvexDampedNumerator_zero]
  exact rawConvexDampedNumerator_isHilbertSchmidt Ω hfinite hpos hd ha
    (by positivity) (by norm_num) (by norm_num) τ hτ

theorem rawUntruncatedSquareNumerator_selfAdjoint (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) :
    IsSelfAdjoint (rawUntruncatedSquareNumerator Ω ha) := by
  have hs (z : FixedProductPowers) :
      IsSelfAdjoint ((rawUntruncatedCoefficient (d := d) ha z).operator volume) :=
    BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _)
  have hQ : IsSelfAdjoint (rawConvexProfileOperator Ω ha 0 0
      ⟨fixedLowXRootPowers, 0, 0⟩ ⟨fixedLowXRootPowers, 0, 0⟩
        1 (by norm_num) .square) :=
    (shellDoubleCommutator_selfAdjoint Ω (supportedMomentumShellTime (d := d) 0 0)).conjugate_self
      (hs fixedLowXRootPowers)
  exact threeWeightNumerator_selfAdjoint (positionProjection_selfAdjoint Ω)
    (hs _) (hs _) (hs _) hQ

theorem rawUntruncatedNumerator_damping_error (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (τ : ℝ≥0) (hτ : 0 < τ) :
    rawUntruncatedSquareNumerator Ω ha - rawUntruncatedNumerator Ω ha τ hτ =
      rawConvexProfileOperator Ω ha 0 0 ⟨fixedLowXRootPowers, 0, 0⟩
        ⟨fixedLowXRootPowers, 0, 0⟩ τ hτ .error := by
  have he := rawConvexProfileOperator_damped_eq Ω ha 0 0
    ⟨fixedLowXRootPowers, 0, 0⟩ ⟨fixedLowXRootPowers, 0, 0⟩ τ hτ
  change _ = rawConvexProfileOperator Ω ha 0 0 _ _ 1 (by norm_num) .square -
    rawConvexProfileOperator Ω ha 0 0 _ _ τ hτ .damped
  rw [he]
  dsimp only [rawUntruncatedSquareNumerator, rawUntruncatedNumerator,
    rawUntruncatedCoefficient, threeWeightNumerator]
  abel

def rawDampingSquareConstant (a : ℝ) (ha : 0 < a) : ℝ :=
  Real.sqrt (rawConvexProfileSquareConstant a ha
    ⟨fixedLowXRootPowers, 0, 0⟩ ⟨fixedLowXRootPowers, 0, 0⟩ .error) / 2

def rawDampingTraceConstant (a : ℝ) (ha : 0 < a) : ℝ :=
  rawConvexProfileTraceConstant a ha
    ⟨fixedLowXRootPowers, 0, 0⟩ ⟨fixedLowXRootPowers, 0, 0⟩ .error / 2

theorem rawDampingSquareConstant_nonneg {a : ℝ} (ha : 0 < a) :
    0 ≤ rawDampingSquareConstant a ha := div_nonneg (Real.sqrt_nonneg _) (by norm_num)

theorem rawDampingTraceConstant_nonneg {a : ℝ} (ha : 0 < a) :
    0 ≤ rawDampingTraceConstant a ha := by
  unfold rawDampingTraceConstant rawConvexProfileTraceConstant
  exact div_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (rawConvexEnvelopeConstant_nonneg ha _) (rawConvexEnvelopeConstant_nonneg ha _))
    (markedOverlapMassBound_nonneg 0 _ 0)) (displacementGaussianHeatConstant_pos _ _).le)
      (by norm_num)

theorem rawUntruncatedNumerator_damping_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a : ℝ}
    (ha : 0 < a) (τ : ℝ≥0) (hτ : 0 < τ) (m : BoundedSymbol (Point d)) :
    let Δ := rawUntruncatedSquareNumerator Ω ha - rawUntruncatedNumerator Ω ha τ hτ
    IsHilbertSchmidt Δ ∧
      hilbertSchmidtNorm Δ ≤ (τ : ℝ) * rawDampingSquareConstant a ha *
        Real.sqrt (relativeHeatMass Ω hfinite) ∧
      IsTraceClass (positionProjection Ω * m.operator volume * Δ) ∧
        ‖operatorTrace (positionProjection Ω * m.operator volume * Δ)‖ ≤
          (m.bound : ℝ) * (τ : ℝ) * rawDampingTraceConstant a ha * relativeHeatMass Ω hfinite := by
  let z : ConvexRetainedPowers := ⟨fixedLowXRootPowers, 0, 0⟩
  have hΔ := rawConvexProfileOperator_hilbertSchmidt_bound Ω hfinite hpos hd ha 0
    (le_rfl : (0 : ℝ) ≤ 0) (by norm_num) z z τ hτ .error
  have hf := contDiff_rawPhysicalConvexProduct (d := d) ha 0 0 z
  have hs := rawPhysicalConvexProduct_supported (d := d) ha 0 0 z
  have hl : PhysicalLowerSupported (physicalXSymbol 0 ((d : ℝ) / 2) 0)
      0 (rawPhysicalConvexProduct a 0 0 z) := hs
  have hp : 2 * (|(0 : ℝ) + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    simp only [NNReal.coe_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), abs_zero, add_zero]
    positivity
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hc := rawPhysicalConvexProduct_control (d := d) ha 0
    (le_rfl : (0 : ℝ) ≤ 0) (by norm_num) z
  have htr := supportedProfile_weighted_projection_trace_highX_le Ω hfinite hpos hd m hτ
    hf hf hs hs hl (rawConvexEnvelopeConstant_nonneg ha z) (rawConvexEnvelopeConstant_nonneg ha z)
    hc hc (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hp e he .error
  dsimp only
  rw [rawUntruncatedNumerator_damping_error]
  refine ⟨hΔ.1, hΔ.2.trans_eq (by
    dsimp only [rawDampingSquareConstant, PositionKernelKind.amplitude, z]; ring), htr.1, ?_⟩
  simp only [mul_zero, zero_div, Real.exp_zero, one_mul] at htr
  exact htr.2.trans_eq (by
    dsimp only [rawDampingTraceConstant, rawConvexProfileTraceConstant,
      rawConvexProfileDegree, PositionKernelKind.amplitude, z]; ring)

theorem rawUntruncatedReference_derivative_symbol_data {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf' : deriv f 0 = 0) (q : ℝ≥0)
    (hq : ∀ x, ‖deriv f x‖ ≤ q) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞)) {a : ℝ} (ha : 0 < a) :
    let F := cfc (fun z : ℂ => deriv f z.re) (rawUntruncatedReference (d := d) ha)
    ∃ m : BoundedSymbol (Point d), F = m.operator volume ∧ m.bound = q ∧
      IsHilbertSchmidt (F * positionProjection Ω) := by
  have h := rawReferenceDerivative_symbol_data hf hf' q hq Ω hfinite ha ((d : ℝ) / 2) 0
  dsimp only at h
  rw [(rawConvexReference_endpoints (d := d) ha ((d : ℝ) / 2)).1,
    rawRetainedReference_stationary ha le_rfl] at h
  obtain ⟨m, hm, hmb, _, hclass⟩ := h
  exact ⟨m, hm, hmb, hclass⟩

set_option maxHeartbeats 800000 in
theorem uniform_rawSmoothTrace_damping_replacement {a : ℝ} (ha : 0 < a)
    (q : ℝ≥0) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 4 ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ τ : ℝ≥0, ∀ hτ : 0 < τ, τ ≤ 1 → ∀ f : ℝ → ℂ,
          ContDiff ℝ ∞ f → HasCompactSupport (deriv f) → f 0 = 0 → deriv f 0 = 0 →
            (∀ x, ‖deriv f x‖ ≤ q) → smoothTraceFourierConstant f ≤ K →
                IsTraceClass (cfc (fun z : ℂ => f z.re) (rawUntruncatedNumerator Ω ha τ hτ)) ∧
                  IsTraceClass (cfc (fun z : ℂ => f z.re) (rawUntruncatedSquareNumerator Ω ha)) ∧
                  ‖operatorTrace (cfc (fun z : ℂ => f z.re) (rawUntruncatedSquareNumerator Ω ha)) -
                    operatorTrace (cfc (fun z : ℂ => f z.re) (rawUntruncatedNumerator Ω ha τ hτ))‖ ≤
                      (τ : ℝ) * C * relativeHeatMass Ω hfinite := by
  obtain ⟨C, D, hC, hD, hdef⟩ := uniform_rawOperatorDefects ha
  let C₂ := rawDampingSquareConstant a ha
  let C₁ := rawDampingTraceConstant a ha
  have hC₂ : 0 ≤ C₂ := rawDampingSquareConstant_nonneg ha
  have hC₁ : 0 ≤ C₁ := rawDampingTraceConstant_nonneg ha
  let Cg := 3 * K * (2 * C + D)
  let Cc := K * D
  let J := (Cg + Cc) * C₂ + (q : ℝ) * C₁ + K * C₂ ^ 2 / 2
  have hCg : 0 ≤ Cg := by dsimp only [Cg]; positivity
  have hCc : 0 ≤ Cc := mul_nonneg hK hD
  refine ⟨J, by dsimp only [J]; positivity, ?_⟩
  intro d hd Ω hfinite hpos τ hτ hτ1 f hf hc hf₀ hf' hq hFK
  let A := rawUntruncatedNumerator Ω ha τ hτ
  let Q := rawUntruncatedSquareNumerator Ω ha
  let Δ := Q - A
  let b := rawUntruncatedReference (d := d) ha
  let F := cfc (fun z : ℂ => deriv f z.re) b
  let P := positionProjection Ω
  have hSA : IsSelfAdjoint A := rawUntruncatedNumerator_selfAdjoint Ω ha τ hτ
  have hSQ : IsSelfAdjoint Q := rawUntruncatedSquareNumerator_selfAdjoint Ω ha
  have hSb : IsSelfAdjoint b := rawUntruncatedReference_selfAdjoint ha
  have hHSA := rawUntruncatedNumerator_isHilbertSchmidt Ω hfinite hpos hd ha τ hτ
  have hfd := (contDiff_infty_iff_deriv.mp hf).2
  have hb := hdef d hd Ω hfinite hpos τ hτ
  have htwo := twoDefects_of_relative_and_commutator (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (norm_positionComplement_le Ω) hb.1 hb.2
  have hG := smoothCfc_twoDefect_control hfd hc.deriv hf' hSA hSb
    (positionProjection_selfAdjoint Ω) htwo.1 htwo.2.1
  have hnG : hilbertSchmidtNorm (cfc (fun z : ℂ => deriv f z.re) A - F * P) ≤
      Cg * Real.sqrt (relativeHeatMass Ω hfinite) := by
    have hn : hilbertSchmidtNorm (cfc (fun z : ℂ => deriv f z.re) A - F * P) ≤
        3 * smoothTraceFourierConstant f * ((2 * C + D) *
          Real.sqrt (relativeHeatMass Ω hfinite)) :=
      (hG.2.trans (mul_le_mul_of_nonneg_left htwo.2.2 (by positivity))).trans_eq
        (by unfold smoothTraceFourierConstant; ring)
    exact hn.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hFK (by norm_num : (0 : ℝ) ≤ 3))
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).trans_eq (by dsimp only [Cg]; ring))
  have hFc := smoothCfc_intertwiner_control hfd hc.deriv hf' hSb hSb P hb.2.1
  have hnFc : hilbertSchmidtNorm (F * P - P * F) ≤ Cc * Real.sqrt (relativeHeatMass Ω hfinite) := by
    have hn := hFc.2.trans (mul_le_mul_of_nonneg_left hb.2.2
      (smoothTraceFourierConstant_nonneg f))
    change hilbertSchmidtNorm _ ≤ smoothTraceFourierConstant f *
      (D * Real.sqrt (relativeHeatMass Ω hfinite)) at hn
    exact hn.trans ((mul_le_mul_of_nonneg_right hFK
      (mul_nonneg hD (Real.sqrt_nonneg _))).trans_eq (by dsimp only [Cc]; ring))
  obtain ⟨m, hm, hmb, _⟩ := rawUntruncatedReference_derivative_symbol_data hf hf' q hq Ω hfinite ha
  change F = m.operator volume at hm
  have hΔ := rawUntruncatedNumerator_damping_control Ω hfinite hpos hd ha τ hτ m
  have hPF : IsTraceClass (P * F * Δ) := by rw [hm]; exact hΔ.2.2.1
  have hnPF : ‖operatorTrace (P * F * Δ)‖ ≤ (τ : ℝ) * ((q : ℝ) * C₁) *
      relativeHeatMass Ω hfinite := by
    rw [hm]
    exact hΔ.2.2.2.trans_eq (by rw [hmb]; ring)
  have ht1 : (τ : ℝ) ≤ 1 := by exact_mod_cast hτ1
  have h := smooth_trace_damping_replacement hf hc hf₀ hf' hSA (hSQ.sub hSA) hHSA
    (relativeHeatMass_nonneg Ω hfinite hpos hd) τ.coe_nonneg ht1 hC₂ hCg hCc
    hΔ.1 hΔ.2.1 hG.1 hnG hFc.1 hnFc hPF hnPF
  have he : A + Δ = Q := by dsimp only [Δ]; abel
  rw [he] at h
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  dsimp only [J]
  gcongr
  exact relativeHeatMass_nonneg Ω hfinite hpos hd

end HighDimensionalNeumannPolya
