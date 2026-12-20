module

public import HighDimensionalNeumannPolya.LowXSingleTrace
public import HighDimensionalNeumannPolya.LowXDampedComparison

/-!
The actual retained numerator with the squared position kernel, and
its heat-damping replacement. The error retains a linear damping
factor in both its Hilbert--Schmidt norm and its weighted single trace.
The coefficients are independent of the retained cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def fixedProductLowXSquareOperator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l R : ℝ) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z w : FixedProductPowers) : FreeL2 d →L[ℂ] FreeL2 d :=
  supportedSquarePositionOperator Ω
    (contDiff_physicalLowXCutoff t R
      (contDiff_physicalFixedProduct ε ha ht hl r hr z.m z.n z.j))
    (contDiff_physicalLowXCutoff t R
      (contDiff_physicalFixedProduct ε ha ht hl r hr w.m w.n w.j))
    ((physicalFixedProduct_supported ε ha t l r z.m z.n z.j).lowXCutoff R)
    ((physicalFixedProduct_supported ε ha t l r w.m w.n w.j).lowXCutoff R)

def fixedLowXSquareNumerator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  let w := fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr
  threeWeightNumerator (positionProjection Ω) ((w fixedLowXRootPowers).operator volume)
    ((w fixedLowXXRootPowers).operator volume) ((w fixedLowXSquarePowers).operator volume)
    (fixedProductLowXSquareOperator Ω ε a ha t l R (hδ.trans_le hδt) hl r hr
      fixedLowXRootPowers fixedLowXRootPowers)

theorem fixedLowXSquareNumerator_sub_damped (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    fixedLowXSquareNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr -
      fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ =
      fixedProductLowXSquareOperator Ω ε a ha t l R (hδ.trans_le hδt) hl r hr
        fixedLowXRootPowers fixedLowXRootPowers -
      fixedProductLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr
        fixedLowXRootPowers fixedLowXRootPowers τ hτ := by
  simp only [fixedLowXSquareNumerator, fixedLowXDampedNumerator, threeWeightNumerator]
  abel

def fixedLowXDampingErrorSquareConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z w : FixedProductPowers) : ℝ :=
  ((2 * fixedProductEnvelopeConstant ε a ha δ T z.m z.n z.j * highXMarkConstant ε T) *
    (2 * fixedProductEnvelopeConstant ε a ha δ T w.m w.n w.j * highXMarkConstant ε T)) ^ 2 *
      frozenOverlapMassBound ε (2 * ((z.m + (z.n + 1) + 1) + (w.m + (w.n + 1) + 1))) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 32) 4

def fixedLowXDampingErrorTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z w : FixedProductPowers) : ℝ :=
  (2 * fixedProductEnvelopeConstant ε a ha δ T z.m z.n z.j * highXMarkConstant ε T) *
    (2 * fixedProductEnvelopeConstant ε a ha δ T w.m w.n w.j * highXMarkConstant ε T) *
      frozenOverlapMassBound ε ((z.m + (z.n + 1) + 1) + (w.m + (w.n + 1) + 1)) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 32) 2

theorem fixedLowXDampingErrorSquareConstant_nonneg (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (δ T : ℝ) (z w : FixedProductPowers) :
    0 ≤ fixedLowXDampingErrorSquareConstant ε a ha δ T z w :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (frozenOverlapMassBound_nonneg ε _ T))
    (displacementGaussianHeatConstant_pos _ 4).le

theorem fixedLowXDampingErrorTraceConstant_nonneg (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (z w : FixedProductPowers) :
    0 ≤ fixedLowXDampingErrorTraceConstant ε a ha δ T z w := by
  unfold fixedLowXDampingErrorTraceConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num)
      (fixedProductEnvelopeConstant_nonneg ε ha hδ hT z.m z.n z.j))
        (highXMarkConstant_nonneg ε hT))
    (mul_nonneg (mul_nonneg (by norm_num)
      (fixedProductEnvelopeConstant_nonneg ε ha hδ hT w.m w.n w.j))
        (highXMarkConstant_nonneg ε hT)))
      (frozenOverlapMassBound_nonneg ε _ T))
        (displacementGaussianHeatConstant_pos _ 2).le

theorem fixedProductLowX_damping_replacement (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) (m : BoundedSymbol (Point d)) :
    let Δ := fixedProductLowXSquareOperator Ω ε a ha t l R (hδ.trans_le hδt) hl r hr z w -
      fixedProductLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr z w τ hτ
    IsHilbertSchmidt Δ ∧
      hilbertSchmidtNorm Δ ≤ (τ : ℝ) / 2 *
        Real.sqrt (fixedLowXDampingErrorSquareConstant ε a ha δ T z w) *
          Real.sqrt (relativeHeatMass Ω hfinite) ∧
      IsTraceClass (positionProjection Ω * m.operator volume * Δ) ∧
        ‖operatorTrace (positionProjection Ω * m.operator volume * Δ)‖ ≤
          (m.bound : ℝ) * ((τ : ℝ) / 2) *
            fixedLowXDampingErrorTraceConstant ε a ha δ T z w * relativeHeatMass Ω hfinite := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hf (v : FixedProductPowers) :=
    contDiff_physicalFixedProduct ε ha ht hl r hr v.m v.n v.j
  have hs (v : FixedProductPowers) :=
    physicalFixedProduct_supported ε ha t l r v.m v.n v.j
  have hC (v : FixedProductPowers) :=
    fixedProductEnvelopeConstant_nonneg ε ha hδ hT v.m v.n v.j
  have hc (v : FixedProductPowers) :=
    (physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr v.m v.n v.j).lowXCutoff
      (hf v) (hC v) hT htT R
  have hcl (v : FixedProductPowers) : 0 ≤
      2 * fixedProductEnvelopeConstant ε a ha δ T v.m v.n v.j * highXMarkConstant ε T :=
    mul_nonneg (mul_nonneg (by norm_num) (hC v)) (highXMarkConstant_nonneg ε hT)
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hheat := supportedDampingError_heat_le Ω hfinite hpos hd hτ
    (contDiff_physicalLowXCutoff t R (hf z)) (contDiff_physicalLowXCutoff t R (hf w))
    ((hs z).lowXCutoff R) ((hs w).lowXCutoff R) (hcl z) (hcl w)
    (hc z) (hc w) ht.le htT hp e he
  have htrace := supportedProfile_weighted_projection_trace_heat_le Ω hfinite hpos hd m hτ
    (contDiff_physicalLowXCutoff t R (hf z)) (contDiff_physicalLowXCutoff t R (hf w))
    ((hs z).lowXCutoff R) ((hs w).lowXCutoff R) (hcl z) (hcl w)
    (hc z) (hc w) ht.le htT hp e he .error
  let Δ := fixedProductLowXSquareOperator Ω ε a ha t l R ht hl r hr z w -
    fixedProductLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr z w τ hτ
  have hbound : hilbertSchmidtSq Δ ≤ ENNReal.ofReal
      (((τ : ℝ) / 2 * Real.sqrt (fixedLowXDampingErrorSquareConstant ε a ha δ T z w)) ^ 2 *
        relativeHeatMass Ω hfinite) := by
    dsimp only [Δ]
    rw [fixedProductLowXDamped_eq_supported Ω ε ha hδ hδt hl hR r hr z w τ hτ]
    convert hheat using 1 <;> try rfl
    congr 1
    rw [mul_pow, Real.sq_sqrt (fixedLowXDampingErrorSquareConstant_nonneg ε a ha δ T z w)]
    dsimp only [fixedLowXDampingErrorSquareConstant, relativeHeatMass]
    ring
  have hnorm := hilbertSchmidtNorm_le_scale_sqrt
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    (hilbertSchmidtNorm_sq_le_of_bound
      (mul_nonneg (sq_nonneg _) (relativeHeatMass_nonneg Ω hfinite hpos hd)) hbound)
  dsimp only
  refine ⟨hbound.trans_lt ENNReal.ofReal_lt_top, hnorm, ?_, ?_⟩
  · rw [fixedProductLowXDamped_eq_supported Ω ε ha hδ hδt hl hR r hr z w τ hτ]
    exact htrace.1
  · rw [fixedProductLowXDamped_eq_supported Ω ε ha hδ hδt hl hR r hr z w τ hτ]
    exact htrace.2.trans_eq (by
      dsimp only [fixedLowXDampingErrorTraceConstant, PositionKernelKind.amplitude,
        PositionKernelKind.degree]
      ring)

theorem fixedLowXNumerator_damping_replacement (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (m : BoundedSymbol (Point d)) :
    let Δ := fixedLowXSquareNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr -
      fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
    IsHilbertSchmidt Δ ∧
      hilbertSchmidtNorm Δ ≤ (τ : ℝ) / 2 *
        Real.sqrt (fixedLowXDampingErrorSquareConstant ε a ha δ T
          fixedLowXRootPowers fixedLowXRootPowers) *
            Real.sqrt (relativeHeatMass Ω hfinite) ∧
      IsTraceClass (positionProjection Ω * m.operator volume * Δ) ∧
        ‖operatorTrace (positionProjection Ω * m.operator volume * Δ)‖ ≤
          (m.bound : ℝ) * ((τ : ℝ) / 2) *
            fixedLowXDampingErrorTraceConstant ε a ha δ T
              fixedLowXRootPowers fixedLowXRootPowers * relativeHeatMass Ω hfinite := by
  dsimp only
  rw [fixedLowXSquareNumerator_sub_damped Ω ε ha hδ hδt hl hR r hr τ hτ]
  exact fixedProductLowX_damping_replacement Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR
    hp r hr fixedLowXRootPowers fixedLowXRootPowers τ hτ m

theorem uniform_fixedLowXNumerator_damping_replacement (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∃ C₂ C₁ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₁ ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
            ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
              ∀ R : ℝ, ∀ hR : 0 ≤ R, ∀ r : Point d,
                ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                  ∀ τ : ℝ≥0, ∀ hτ : 0 < τ, ∀ m : BoundedSymbol (Point d),
                    let Δ := fixedLowXSquareNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr -
                      fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
                    IsHilbertSchmidt Δ ∧
                      hilbertSchmidtNorm Δ ≤ (τ : ℝ) * C₂ *
                        Real.sqrt (relativeHeatMass Ω hfinite) ∧
                      IsTraceClass (positionProjection Ω * m.operator volume * Δ) ∧
                        ‖operatorTrace (positionProjection Ω * m.operator volume * Δ)‖ ≤
                          (m.bound : ℝ) * (τ : ℝ) * C₁ * relativeHeatMass Ω hfinite := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨Real.sqrt (fixedLowXDampingErrorSquareConstant ε a ha δ T
      fixedLowXRootPowers fixedLowXRootPowers) / 2,
    fixedLowXDampingErrorTraceConstant ε a ha δ T fixedLowXRootPowers fixedLowXRootPowers / 2,
    div_nonneg (Real.sqrt_nonneg _) (by norm_num),
    div_nonneg (fixedLowXDampingErrorTraceConstant_nonneg ε ha hδ (hδ.le.trans hδT) _ _)
      (by norm_num), max D 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR r hr τ hτ m
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  obtain ⟨hclass, hnorm, htrace, htr⟩ :=
    fixedLowXNumerator_damping_replacement Ω hfinite hpos hd4 ε ha hδ hδt htT hl hl2 hR
      hp r hr τ hτ m
  exact ⟨hclass, hnorm.trans_eq (by ring), htrace, htr.trans_eq (by ring)⟩

end HighDimensionalNeumannPolya
