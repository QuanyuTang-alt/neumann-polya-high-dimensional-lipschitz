module

public import HighDimensionalNeumannPolya.PhysicalSupportAnchor

/-!
The actual damped factor with a bounded support anchor on its right.
The anchor keeps the factor identical inside a closed retained word.
All quantitative constants precede the dimension and cutoff thresholds.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def retainedGAnchoredDampedOperator (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (z : PositiveRetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G z.powers z.positiveCutoff).operator volume *
    dampedPositionOperator Ω τ hτ * (physicalSupportAnchorSymbol ε t).operator volume

def retainedGMarkedAnchoredDampedOperator (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G H : ℝ) (z : RetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (retainedGMarkedSymbol ε ha ht hl r hr R G H z).operator volume *
    dampedPositionOperator Ω τ hτ * (physicalSupportAnchorSymbol ε t).operator volume

def retainedGAnchoredSquareConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : RetainedGPowers) : ℝ :=
  (retainedGEnvelopeConstant ε a ha δ T z * highXMarkConstant ε (T + 1)) ^ 2 *
    frozenOverlapMassBound ε (2 * (z.degree + 1)) (T + 1) *
      displacementGaussianHeatConstant (fullWeightExponent ε / 32) 2

def retainedGMarkedAnchoredSquareConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : RetainedGPowers) : ℝ :=
  (2 * retainedGEnvelopeConstant ε a ha δ T z * highGMarkConstant ε *
    highXMarkConstant ε (T + 1)) ^ 2 *
      markedOverlapMassBound ε (2 * ((z.degree + 1) + 1)) (T + 1) *
        displacementGaussianHeatConstant (fullWeightExponent ε / 64) 2

def retainedGMarkedAnchoredTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : RetainedGPowers) : ℝ :=
  (2 * retainedGEnvelopeConstant ε a ha δ T z * highGMarkConstant ε *
    highXMarkConstant ε (T + 1)) *
      markedOverlapMassBound ε ((z.degree + 1) + 1) (T + 1) *
        displacementGaussianHeatConstant (fullWeightExponent ε / 64) 1

theorem retainedGAnchoredSquareConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : RetainedGPowers) : 0 ≤ retainedGAnchoredSquareConstant ε a ha δ T z :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (frozenOverlapMassBound_nonneg ε _ _))
    (displacementGaussianHeatConstant_pos _ _).le

theorem retainedGMarkedAnchoredSquareConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : RetainedGPowers) :
    0 ≤ retainedGMarkedAnchoredSquareConstant ε a ha δ T z :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (markedOverlapMassBound_nonneg ε _ _))
    (displacementGaussianHeatConstant_pos _ _).le

theorem retainedGAnchoredDamped_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (z : PositiveRetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    IsTraceClass (retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G z τ hτ) :=
  physicalSupportedKernelAnchor_isTraceClass Ω hfinite ε
    (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G z.powers)
    (physicalRetainedGPower_supported ε ha t l r R G z.powers) _ (fun _ => rfl) τ hτ .damped

theorem retainedGMarkedAnchoredDamped_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G H : ℝ) (z : RetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    IsTraceClass (retainedGMarkedAnchoredDampedOperator Ω ε ha ht hl r hr R G H z τ hτ) :=
  physicalSupportedKernelAnchor_isTraceClass Ω hfinite ε
    (contDiff_physicalHighGCutoff H (contDiff_physicalRetainedGPower ε ha ht hl r hr R G z))
    ((physicalRetainedGPower_supported ε ha t l r R G z).highGCutoff H)
      _ (fun _ => rfl) τ hτ .damped

theorem retainedGAnchoredDamped_hilbertSchmidt_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 1 + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (z : PositiveRetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let S := retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G z τ hτ
    IsHilbertSchmidt S ∧ hilbertSchmidtNorm S ≤
      Real.sqrt (retainedGAnchoredSquareConstant ε a ha δ T z.powers) *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hf := contDiff_physicalRetainedGPower ε ha ht hl r hr R G z.powers
  have hs := physicalRetainedGPower_supported ε ha t l r R G z.powers
  have hC := retainedGEnvelopeConstant_nonneg ε ha hδ hT z.powers
  have hfc := (physicalRetainedGPower_control hd ε ha hδ hδt htT hl hl2 r hr R G z.powers).time_mono
    hs hC (s := t + 1)
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hheat := supportedDampedOperator_heat_le (T := T + 1) Ω hfinite hpos hd hτ hf
    (contDiff_physicalSupportAnchor ε t) (hs.time_mono (by linarith only [ht]))
    (physicalSupportAnchor_supported ε t) hC
    (highXMarkConstant_nonneg ε (by linarith only [hT])) hfc
    (physicalSupportAnchor_control ε hT htT)
    (by linarith only [ht] : 0 ≤ t + 1) (by linarith only [htT]) hp e he
  have heq : supportedDampedOperator Ω hτ hf (contDiff_physicalSupportAnchor ε t)
      (hs.time_mono (by linarith only [ht])) (physicalSupportAnchor_supported ε t) =
      retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G z τ hτ := by
    have he₁ : (supportedPolynomialBoundedSymbol hf
        (hs.time_mono (s := t + 1) (by linarith only [ht]))).operator volume =
        (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G z.powers z.positiveCutoff).operator volume :=
      BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun _ => rfl)
    have he₂ : (supportedPolynomialBoundedSymbol (contDiff_physicalSupportAnchor (d := d) ε t)
        (physicalSupportAnchor_supported ε t)).operator volume =
        (physicalSupportAnchorSymbol ε t).operator volume :=
      BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun _ => rfl)
    change (supportedPolynomialBoundedSymbol hf _).operator volume *
      (dampedPositionOperator Ω τ hτ *
        (supportedPolynomialBoundedSymbol (contDiff_physicalSupportAnchor ε t) _).operator volume) =
      (_ * dampedPositionOperator Ω τ hτ) * _
    rw [he₁, he₂, mul_assoc]
  rw [heq] at hheat
  have hhs : hilbertSchmidtSq
      (retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G z τ hτ) ≤
      ENNReal.ofReal (retainedGAnchoredSquareConstant ε a ha δ T z.powers *
        relativeHeatMass Ω hfinite) := by
    simpa only [retainedGAnchoredSquareConstant, relativeHeatMass, mul_assoc] using hheat
  refine ⟨hhs.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (retainedGAnchoredSquareConstant_nonneg ε a ha δ T z.powers)]
  exact hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (retainedGAnchoredSquareConstant_nonneg ε a ha δ T z.powers)
      (relativeHeatMass_nonneg Ω hfinite hpos hd)) hhs

theorem retainedGMarkedAnchoredDamped_bounds (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t + 1 + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G : ℝ) {H : ℝ} (hH : 0 ≤ H) (z : RetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let S := retainedGMarkedAnchoredDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr R G H z τ hτ
    IsHilbertSchmidt S ∧
      hilbertSchmidtNorm S ≤ Real.sqrt (fixedProductMarkGain ε .highG H) *
        Real.sqrt (retainedGMarkedAnchoredSquareConstant ε a ha δ T z) *
          Real.sqrt (relativeHeatMass Ω hfinite) ∧
      IsTraceClass (positionProjection Ω * S) ∧
        ‖operatorTrace (positionProjection Ω * S)‖ ≤ fixedProductMarkGain ε .highG H *
          retainedGMarkedAnchoredTraceConstant ε a ha δ T z * relativeHeatMass Ω hfinite := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hf := contDiff_physicalRetainedGPower ε ha ht hl r hr R G z
  have hs := physicalRetainedGPower_supported ε ha t l r R G z
  have hC := retainedGEnvelopeConstant_nonneg ε ha hδ hT z
  have hc := (physicalRetainedGPower_control hd ε ha hδ hδt htT hl hl2 r hr R G z).time_mono
    hs hC (s := t + 1)
  have hm := contDiff_physicalHighGCutoff (ε := ε) H hf
  have hsm := (hs.time_mono (s := t + 1) (by linarith only [ht])).highGCutoff H
  have hcm := hc.highGCutoff hf hC H
  have hCm : 0 ≤ 2 * retainedGEnvelopeConstant ε a ha δ T z * highGMarkConstant ε :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (highGMarkConstant_nonneg ε)
  have hCa := highXMarkConstant_nonneg ε (by linarith only [hT] : 0 ≤ T + 1)
  have hca := physicalSupportAnchor_control (d := d) ε hT htT
  have ht1 : 0 ≤ t + 1 := by linarith only [ht]
  have htT1 : t + 1 ≤ T + 1 := by linarith only [htT]
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hheat := supportedProfileOperator_highG_heat_le Ω hfinite hpos hd hτ hm
    (contDiff_physicalSupportAnchor ε t) hsm (physicalSupportAnchor_supported ε t)
    (physicalHighGCutoff_lowerSupported ε H _) (div_nonneg hH (by norm_num))
    hCm hCa hcm hca ht1 htT1 hp e he .damped
  have htr := supportedProfile_projection_trace_highG_le Ω hfinite hpos hd hτ hm
    (contDiff_physicalSupportAnchor ε t) hsm (physicalSupportAnchor_supported ε t)
    (physicalHighGCutoff_lowerSupported ε H _) (div_nonneg hH (by norm_num))
    hCm hCa hcm hca ht1 htT1 hp e he .damped
  have he₁ : (supportedPolynomialBoundedSymbol hm hsm).operator volume =
      (retainedGMarkedSymbol ε ha ht hl r hr R G H z).operator volume :=
    BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun _ => rfl)
  have he₂ : (supportedPolynomialBoundedSymbol (contDiff_physicalSupportAnchor (d := d) ε t)
      (physicalSupportAnchor_supported ε t)).operator volume =
      (physicalSupportAnchorSymbol ε t).operator volume :=
    BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun _ => rfl)
  have heq : supportedProfileOperator Ω hτ hm (contDiff_physicalSupportAnchor ε t)
      hsm (physicalSupportAnchor_supported ε t) .damped =
      retainedGMarkedAnchoredDampedOperator Ω ε ha ht hl r hr R G H z τ hτ := by
    change (supportedPolynomialBoundedSymbol hm hsm).operator volume *
      (dampedPositionOperator Ω τ hτ *
        (supportedPolynomialBoundedSymbol (contDiff_physicalSupportAnchor ε t)
          (physicalSupportAnchor_supported ε t)).operator volume) = _
    rw [he₁, he₂]
    exact (mul_assoc _ _ _).symm
  rw [heq] at hheat htr
  have hhs : hilbertSchmidtSq
      (retainedGMarkedAnchoredDampedOperator Ω ε ha ht hl r hr R G H z τ hτ) ≤
      ENNReal.ofReal (fixedProductMarkGain ε .highG H *
        retainedGMarkedAnchoredSquareConstant ε a ha δ T z * relativeHeatMass Ω hfinite) := by
    convert hheat using 1
    congr 1
    dsimp only [fixedProductMarkGain, retainedGMarkedAnchoredSquareConstant, relativeHeatMass,
      PositionKernelKind.amplitude, PositionKernelKind.degree]
    rw [show -fullWeightExponent ε * (H / 2) ^ 2 / 4 =
      -fullWeightExponent ε * H ^ 2 / 16 by ring]
    ring
  have hη := (fixedProductMarkGain_pos ε .highG H).le
  have hK := retainedGMarkedAnchoredSquareConstant_nonneg ε a ha δ T z
  refine ⟨hhs.trans_lt ENNReal.ofReal_lt_top, ?_,
    (retainedGMarkedAnchoredDamped_isTraceClass Ω hfinite ε ha ht hl r hr R G H z τ hτ).comp_left _,
    ?_⟩
  · apply hilbertSchmidtNorm_le_scale_sqrt
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt hη, Real.sq_sqrt hK]
    exact hilbertSchmidtNorm_sq_le_of_bound
      (mul_nonneg (mul_nonneg hη hK) (relativeHeatMass_nonneg Ω hfinite hpos hd)) hhs
  · convert htr using 1
    dsimp only [fixedProductMarkGain, retainedGMarkedAnchoredTraceConstant,
      PositionKernelKind.amplitude, PositionKernelKind.degree]
    rw [show -fullWeightExponent ε * (H / 2) ^ 2 / 4 =
      -fullWeightExponent ε * H ^ 2 / 16 by ring]
    ring

theorem retainedGMarkedSymbol_left_anchoredDamped (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G H : ℝ) (z : RetainedGPowers) (v : PositiveRetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume *
      retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G v τ hτ =
        retainedGMarkedAnchoredDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr
          R G H (z.advance v) τ hτ := by
  unfold retainedGAnchoredDampedOperator retainedGMarkedAnchoredDampedOperator
  rw [← mul_assoc, ← mul_assoc, ← retainedGMarkedSymbol_operator_mul]
  rfl

end HighDimensionalNeumannPolya
