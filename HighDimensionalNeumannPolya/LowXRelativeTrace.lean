module

public import HighDimensionalNeumannPolya.LowXDampedTrace
public import HighDimensionalNeumannPolya.LowXSingleTrace
public import HighDimensionalNeumannPolya.ThreeWeightCyclicTrace

/-!
The complete relative smooth trace estimate at a fixed retained cutoff.
The actual cyclic linear term is bounded from source parameters, and
all constants precede the domain, dimension and damping time.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem fixedLowXTraceBudget_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    {δ T R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (zs : List FixedProductPowers) :
    0 ≤ fixedLowXTraceBudget ε a ha δ T R zs := by
  have hp : ∀ ws, 0 ≤ fixedLowXProductBudget δ R ws := by
    intro ws
    induction ws with
    | nil => exact zero_le_one
    | cons z ws ih => exact mul_nonneg (fixedProductLowXBound_nonneg hδ hR z) ih
  have hc : ∀ ws, 0 ≤ fixedLowXCommutatorBudget ε a ha δ T R ws := by
    intro ws
    induction ws with
    | nil => exact le_rfl
    | cons z ws ih =>
      exact add_nonneg (mul_nonneg (fixedProductLowXBound_nonneg hδ hR z) ih)
        (mul_nonneg (Real.sqrt_nonneg _) (hp ws))
  induction zs with
  | nil => exact le_rfl
  | cons z zs ih =>
    exact add_nonneg (mul_nonneg (fixedProductLowXBound_nonneg hδ hR z) ih)
      (mul_nonneg (Real.sqrt_nonneg _) (hc zs))

theorem fixedLowXReferenceCommutatorConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    {δ T R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    0 ≤ fixedLowXReferenceCommutatorConstant ε a ha δ T R := by
  dsimp only [fixedLowXReferenceCommutatorConstant, fixedProductLowXCommutatorConstant,
    fixedProductLowXBound]
  positivity

def fixedLowXLinearTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  (q : ℝ) * (fixedLowXTraceBudget ε a ha δ T R [fixedLowXXRootPowers, fixedLowXRootPowers] +
    fixedLowXTraceBudget ε a ha δ T R [fixedLowXRootPowers, fixedLowXXRootPowers] +
    fixedLowXTraceBudget ε a ha δ T R
      [fixedLowXRootPowers, fixedLowXSquarePowers, fixedLowXRootPowers]) +
    smoothTraceFourierConstant f * fixedLowXReferenceCommutatorConstant ε a ha δ T R ^ 2 +
    (q : ℝ) * fixedLowXDampedSingleTraceConstant ε a ha δ T fixedLowXRootPowers fixedLowXRootPowers +
    smoothTraceFourierConstant f * fixedLowXReferenceCommutatorConstant ε a ha δ T R *
      Real.sqrt (fixedLowXDampedPositionConstant ε a ha δ T fixedLowXRootPowers fixedLowXRootPowers)

theorem fixedLowXLinearTraceConstant_nonneg (ε : ℝ≥0) {a δ T R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (q : ℝ≥0) (f : ℝ → ℂ) :
    0 ≤ fixedLowXLinearTraceConstant ε a ha δ T R q f := by
  unfold fixedLowXLinearTraceConstant
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg q.coe_nonneg (add_nonneg (add_nonneg
      (fixedLowXTraceBudget_nonneg ε a ha hδ hR _)
      (fixedLowXTraceBudget_nonneg ε a ha hδ hR _))
      (fixedLowXTraceBudget_nonneg ε a ha hδ hR _)))
    (mul_nonneg (smoothTraceFourierConstant_nonneg f) (sq_nonneg _)))
    (mul_nonneg q.coe_nonneg (fixedLowXDampedSingleTraceConstant_nonneg ε ha hδ hT _ _)))
    (mul_nonneg (mul_nonneg (smoothTraceFourierConstant_nonneg f)
      (fixedLowXReferenceCommutatorConstant_nonneg ε a ha hδ hR)) (Real.sqrt_nonneg _))

variable {d : ℕ}

def fixedLowXDerivativeLetter (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (q : ℝ≥0) (f : ℝ → ℂ) : ProjectionLetter (FreeL2 d) where
  operator := cfc (fun z : ℂ => deriv f z.re)
    (fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr)
  bound := q
  commutatorBound := Real.toNNReal
    (smoothTraceFourierConstant f * fixedLowXReferenceCommutatorConstant ε a ha δ T R)

theorem fixedLowXDerivativeLetter_commutatorBound (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (q : ℝ≥0) (f : ℝ → ℂ) :
    ((fixedLowXDerivativeLetter ε a ha δ T t l R hδ hδt hl hR r hr q f).commutatorBound : ℝ) =
      smoothTraceFourierConstant f * fixedLowXReferenceCommutatorConstant ε a ha δ T R :=
  Real.coe_toNNReal _ (mul_nonneg (smoothTraceFourierConstant_nonneg f)
    (fixedLowXReferenceCommutatorConstant_nonneg ε a ha hδ hR))

theorem fixedLowXDerivativeLetter_controlled {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
      (fixedLowXDerivativeLetter ε a ha δ T t l R hδ hδt hl hR r hr q f) := by
  let letter := fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr
  have hc := fixedProductLowXLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hp r hr
  have hcomm := threeWeight_reference_commutator_control (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers) (letter fixedLowXSquarePowers)
    (hc _) (hc _) (hc _)
  have hbudget := (fixedLowXNumerator_budgets ε ha hδ hδt hl hR r hr (T := T)).2
  dsimp only [letter] at hcomm
  rw [hbudget] at hcomm
  have hb := fixedLowXReference_selfAdjoint ε ha hδ hδt hl hR r hr
  have hfderiv := (contDiff_infty_iff_deriv.mp hf).2
  have hF := smoothCfc_intertwiner_control hfderiv hcomp.deriv hf' hb hb (positionProjection Ω)
    hcomm.1
  refine ⟨?_, hF.1, ?_⟩
  · change ‖cfc (fun z : ℂ => deriv f z.re)
      (fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr)‖ ≤ q
    rw [← fixedLowXReferenceSymbol_operator ε ha hδ hδt hl hR r hr,
      boundedSymbolRealTest_cfc _ _ hfderiv.continuous q hq]
    exact BoundedSymbol.norm_operator_le _ _
  · rw [fixedLowXDerivativeLetter_commutatorBound ε ha hδ hδt hl hR r hr q f]
    exact (hF.2.trans (mul_le_mul_of_nonneg_left hcomm.2
      (smoothTraceFourierConstant_nonneg f))).trans_eq (by
        dsimp only [smoothTraceFourierConstant]; ring)

set_option maxHeartbeats 800000 in
theorem fixedLowXDampedNumerator_linear_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
    let b := fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr
    IsTraceClass (relativeCyclicLinearTerm P A b f) ∧
      ‖operatorTrace (relativeCyclicLinearTerm P A b f)‖ ≤
        fixedLowXLinearTraceConstant ε a ha δ T R q f * relativeHeatMass Ω hfinite := by
  dsimp only
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  let letter := fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr
  let fl := fixedLowXDerivativeLetter ε a ha δ T t l R hδ hδt hl hR r hr q f
  have hc := fixedProductLowXLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hp0 r hr
  have hfl := fixedLowXDerivativeLetter_controlled hf hcomp hf' q hq Ω hfinite hpos hd ε ha hδ hδt
    htT hl hl2 hR hp0 r hr
  have hL := fixedProductLowXDamped_hilbertSchmidt_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hp r hr fixedLowXRootPowers fixedLowXRootPowers τ hτ
  let m := boundedSymbolRealTest (fixedLowXReferenceSymbol ε a ha δ t l R hδ hδt hl hR r hr)
    (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable q hq
  have hm : fl.operator = m.operator volume := by
    dsimp only [fl, fixedLowXDerivativeLetter]
    rw [← fixedLowXReferenceSymbol_operator ε ha hδ hδt hl hR r hr]
    exact boundedSymbolRealTest_cfc _ _ (contDiff_infty_iff_deriv.mp hf).2.continuous q hq
  have hs := fixedProductLowXDamped_weighted_single_trace Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hp r hr fixedLowXRootPowers fixedLowXRootPowers τ hτ m
  rw [← hm] at hs
  have h := threeWeight_cyclic_linear_trace_le (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) fl
    (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers) (letter fixedLowXSquarePowers)
    hfl (hc _) (hc _) (hc _) hL.1 hL.2 hs.1 hs.2
  have hbudget : threeWeightCyclicTraceBudget fl (letter fixedLowXRootPowers)
      (letter fixedLowXXRootPowers) (letter fixedLowXSquarePowers) =
        (q : ℝ) * (fixedLowXTraceBudget ε a ha δ T R [fixedLowXXRootPowers, fixedLowXRootPowers] +
          fixedLowXTraceBudget ε a ha δ T R [fixedLowXRootPowers, fixedLowXXRootPowers] +
          fixedLowXTraceBudget ε a ha δ T R
            [fixedLowXRootPowers, fixedLowXSquarePowers, fixedLowXRootPowers]) +
          smoothTraceFourierConstant f * fixedLowXReferenceCommutatorConstant ε a ha δ T R ^ 2 := by
    have hb₁ := fixedProductLowXWord_budgets ε a ha δ T t l R hδ hδt hl hR r hr
      [fixedLowXXRootPowers, fixedLowXRootPowers]
    have hb₂ := fixedProductLowXWord_budgets ε a ha δ T t l R hδ hδt hl hR r hr
      [fixedLowXRootPowers, fixedLowXXRootPowers]
    have hb₃ := fixedProductLowXWord_budgets ε a ha δ T t l R hδ hδt hl hR r hr
      [fixedLowXRootPowers, fixedLowXSquarePowers, fixedLowXRootPowers]
    have hb := (fixedLowXNumerator_budgets ε ha hδ hδt hl hR r hr (T := T)).2
    dsimp only at hb₁ hb₂ hb₃ hb
    change threeWeightCyclicTraceBudget _ _ _ _ = _ at ⊢
    dsimp only [threeWeightCyclicTraceBudget, projectionTraceBudget]
    simp only [fl, fixedLowXDerivativeLetter, Real.coe_toNNReal _ (mul_nonneg
      (smoothTraceFourierConstant_nonneg f)
        (fixedLowXReferenceCommutatorConstant_nonneg ε a ha hδ hR))]
    dsimp only [letter] at ⊢
    rw [← hb₁.2.2, ← hb₂.2.2, ← hb₃.2.2, ← hb]
    simp only [threeWeightReferenceBudget, List.map_cons, List.map_nil,
      projectionTraceBudget, projectionCommutatorBudget, projectionProductBudget]
    ring
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [hbudget]
  simp only [fl, fixedLowXDerivativeLetter, Real.coe_toNNReal _ (mul_nonneg
    (smoothTraceFourierConstant_nonneg f)
      (fixedLowXReferenceCommutatorConstant_nonneg ε a ha hδ hR))]
  rfl

def fixedLowXRelativeTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  43 * smoothTraceFourierConstant f *
    (2 * fixedLowXNumeratorDefectConstant ε a ha δ T R +
      fixedLowXReferenceCommutatorConstant ε a ha δ T R) ^ 2 +
    fixedLowXLinearTraceConstant ε a ha δ T R q f

theorem fixedLowXRelativeTraceConstant_nonneg (ε : ℝ≥0) {a δ T R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (q : ℝ≥0) (f : ℝ → ℂ) :
    0 ≤ fixedLowXRelativeTraceConstant ε a ha δ T R q f :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (smoothTraceFourierConstant_nonneg f))
    (sq_nonneg _)) (fixedLowXLinearTraceConstant_nonneg ε ha hδ hT hR q f)

set_option maxHeartbeats 800000 in
theorem fixedLowXDampedNumerator_relative_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
    IsTraceClass (cfc (fun z : ℂ => f z.re) A) ∧
      ‖operatorTrace (cfc (fun z : ℂ => f z.re) A) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, f (fixedLowXClassicalValue ε a t l R r ξ)‖ ≤
            fixedLowXRelativeTraceConstant ε a ha δ T R q f * relativeHeatMass Ω hfinite := by
  dsimp only
  have hTaylor := fixedLowXDampedNumerator_cyclic_taylor hf hcomp hf₀ hf' Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hp r hr τ hτ
  have hLinear := fixedLowXDampedNumerator_linear_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hp r hr τ hτ
  refine ⟨hTaylor.2.1, ?_⟩
  have htri := norm_add_le
    ((operatorTrace (cfc (fun z : ℂ => f z.re)
      (fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ)) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, f (fixedLowXClassicalValue ε a t l R r ξ)) -
      operatorTrace (relativeCyclicLinearTerm (positionProjection Ω)
        (fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ)
        (fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr) f))
    (operatorTrace (relativeCyclicLinearTerm (positionProjection Ω)
      (fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ)
      (fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr) f))
  rw [sub_add_cancel] at htri
  apply (htri.trans (add_le_add hTaylor.2.2 hLinear.2)).trans_eq
  rw [mul_pow, Real.sq_sqrt (relativeHeatMass_nonneg Ω hfinite hpos hd)]
  dsimp only [fixedLowXRelativeTraceConstant]
  ring

theorem uniform_fixedLowXDampedNumerator_relative_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (_hδT : δ ≤ T) :
    ∃ q : ℝ≥0, (∀ x, ‖deriv f x‖ ≤ q) ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞),
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
          ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ R : ℝ, ∀ hR : 0 ≤ R, ∀ r : Point d,
            ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
              let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
              IsTraceClass (cfc (fun z : ℂ => f z.re) A) ∧
                ‖operatorTrace (cfc (fun z : ℂ => f z.re) A) -
                  (domainVolume (Ω : Set (Point d)) : ℂ) *
                    ∫ ξ, f (fixedLowXClassicalValue ε a t l R r ξ)‖ ≤
                      fixedLowXRelativeTraceConstant ε a ha δ T R q f *
                        relativeHeatMass Ω hfinite := by
  obtain ⟨q, _, hq, _⟩ := smoothDerivative_bounded_lipschitz hf hcomp
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨q, hq, max D 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR r hr τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  exact fixedLowXDampedNumerator_relative_trace_bound hf hcomp hf₀ hf' q hq Ω hfinite hpos hd4 ε
    ha hδ hδt htT hl hl2 hR hp r hr τ hτ

end HighDimensionalNeumannPolya
