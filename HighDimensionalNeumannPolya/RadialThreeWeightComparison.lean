module

public import HighDimensionalNeumannPolya.RadialDampedTrace
public import HighDimensionalNeumannPolya.ThreeWeightCyclicTrace
public import HighDimensionalNeumannPolya.BoundedSymbolTests
public import HighDimensionalNeumannPolya.SmoothTestBound
public import HighDimensionalNeumannPolya.BoundedSymbolLinear

/-!
The genuine radial three-weight numerator, including zero radial shift.
Its localized reference and two relative defects are derived from
compact radial profiles and the domain's relative heat mass.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def radialThreeWeightCommutatorConstant (T : ℝ)
    (u w k : CompactRadialProfile) : ℝ :=
  radialCommutatorBudget T [w, u] + radialCommutatorBudget T [u, w] +
    radialCommutatorBudget T [u, k, u]

def radialThreeWeightDefectConstant (T : ℝ)
    (u w k : CompactRadialProfile) : ℝ :=
  ((u.bound : ℝ) * k.bound + w.bound) * u.commutatorBound T +
    (u.bound : ℝ) * w.commutatorBound T +
    (u.bound : ℝ) ^ 2 * k.commutatorBound T +
    Real.sqrt (radialDampedSquareConstant T u u)

theorem radialProductBudget_nonneg (us : List CompactRadialProfile) :
    0 ≤ radialProductBudget us := by
  induction us with
  | nil => exact zero_le_one
  | cons u us ih => exact mul_nonneg u.bound.coe_nonneg ih

theorem radialCommutatorBudget_nonneg (T : ℝ) (us : List CompactRadialProfile) :
    0 ≤ radialCommutatorBudget T us := by
  induction us with
  | nil => exact le_rfl
  | cons u us ih =>
    exact add_nonneg (mul_nonneg u.bound.coe_nonneg ih)
      (mul_nonneg (u.commutatorBound T).coe_nonneg (radialProductBudget_nonneg us))

theorem radialTraceBudget_nonneg (T : ℝ) (us : List CompactRadialProfile) :
    0 ≤ radialTraceBudget T us := by
  induction us with
  | nil => exact le_rfl
  | cons u us ih =>
    exact add_nonneg (mul_nonneg u.bound.coe_nonneg ih)
      (mul_nonneg (u.commutatorBound T).coe_nonneg (radialCommutatorBudget_nonneg T us))

theorem radialThreeWeightCommutatorConstant_nonneg (T : ℝ)
    (u w k : CompactRadialProfile) :
    0 ≤ radialThreeWeightCommutatorConstant T u w k :=
  add_nonneg (add_nonneg (radialCommutatorBudget_nonneg T _)
    (radialCommutatorBudget_nonneg T _)) (radialCommutatorBudget_nonneg T _)

theorem radialThreeWeightDefectConstant_nonneg (T : ℝ)
    (u w k : CompactRadialProfile) :
    0 ≤ radialThreeWeightDefectConstant T u w k := by
  unfold radialThreeWeightDefectConstant
  positivity

variable {d : ℕ}

def radialThreeWeightNumerator (Ω : Opens (Point d)) (v : ℝ)
    (u w k : CompactRadialProfile) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  threeWeightNumerator (positionProjection Ω) ((u.symbol v).operator volume)
    ((w.symbol v).operator volume) ((k.symbol v).operator volume)
    (radialDampedOperator Ω v u u τ hτ)

def radialThreeWeightReference (v : ℝ) (u w k : CompactRadialProfile) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  threeWeightReference ((u.symbol v).operator volume)
    ((w.symbol v).operator volume) ((k.symbol v).operator volume)

def radialThreeWeightReferenceSymbol (v : ℝ) (u w k : CompactRadialProfile) :
    BoundedSymbol (Point d) :=
  boundedSymbolSub
    (boundedSymbolAdd (boundedSymbolMul (w.symbol v) (u.symbol v))
      (boundedSymbolMul (u.symbol v) (w.symbol v)))
    (boundedSymbolMul (boundedSymbolMul (u.symbol v) (k.symbol v)) (u.symbol v))

def radialThreeWeightClassicalValue (v : ℝ) (u w k : CompactRadialProfile)
    (ξ : Point d) : ℝ :=
  2 * u.profile (shellX d v ξ) * w.profile (shellX d v ξ) -
    u.profile (shellX d v ξ) ^ 2 * k.profile (shellX d v ξ)

theorem radialThreeWeightReferenceSymbol_operator (v : ℝ) (u w k : CompactRadialProfile) :
    (radialThreeWeightReferenceSymbol (d := d) v u w k).operator volume =
      radialThreeWeightReference v u w k := by
  simp only [radialThreeWeightReferenceSymbol, boundedSymbolSub_operator,
    boundedSymbolAdd_operator, boundedSymbolMul_operator, radialThreeWeightReference,
    threeWeightReference]

theorem radialThreeWeightReferenceSymbol_value (v : ℝ) (u w k : CompactRadialProfile)
    (ξ : Point d) :
    (radialThreeWeightReferenceSymbol v u w k).symbol ξ =
      (radialThreeWeightClassicalValue v u w k ξ : ℂ) := by
  change (w.profile (shellX d v ξ) : ℂ) * u.profile (shellX d v ξ) +
    u.profile (shellX d v ξ) * w.profile (shellX d v ξ) -
    u.profile (shellX d v ξ) * k.profile (shellX d v ξ) *
      u.profile (shellX d v ξ) = _
  unfold radialThreeWeightClassicalValue
  push_cast
  ring

theorem CompactRadialProfile.symbol_selfAdjoint (u : CompactRadialProfile) (v : ℝ) :
    IsSelfAdjoint ((u.symbol (d := d) v).operator volume) :=
  BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _)

theorem radialThreeWeightNumerator_selfAdjoint (Ω : Opens (Point d)) (v : ℝ)
    (u w k : CompactRadialProfile) (τ : ℝ≥0) (hτ : 0 < τ) :
    IsSelfAdjoint (radialThreeWeightNumerator Ω v u w k τ hτ) := by
  have hL := (dampedPositionOperator_selfAdjoint Ω hτ).conjugate_self
    (u.symbol_selfAdjoint (d := d) v)
  change IsSelfAdjoint
    ((u.symbol v).operator volume * dampedPositionOperator Ω τ hτ *
      (u.symbol v).operator volume) at hL
  exact threeWeightNumerator_selfAdjoint (positionProjection_selfAdjoint Ω)
    (u.symbol_selfAdjoint v) (w.symbol_selfAdjoint v) (k.symbol_selfAdjoint v) hL

theorem radialThreeWeightReference_selfAdjoint (v : ℝ) (u w k : CompactRadialProfile) :
    IsSelfAdjoint (radialThreeWeightReference (d := d) v u w k) :=
  threeWeightReference_selfAdjoint
    (u.symbol_selfAdjoint v) (w.symbol_selfAdjoint v) (k.symbol_selfAdjoint v)

theorem radialThreeWeightReferenceSymbol_supported (u w k : CompactRadialProfile)
    {v t : ℝ} (hu : v + u.radius ≤ t) (hw : v + w.radius ≤ t)
    (hk : v + k.radius ≤ t) :
    ∀ ξ : Point d, (frozenFrequencyRadius 0 ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ →
      (radialThreeWeightReferenceSymbol v u w k).symbol ξ = 0 := by
  intro ξ hξ
  have hx : shellX d t ξ < 0 := by
    rw [← frozenXSymbol_zero_eq_shellX]
    exact frozenXSymbol_neg_outside 0 ((d : ℝ) / 2) t ξ hξ
  simp only [radialThreeWeightReferenceSymbol, boundedSymbolSub, boundedSymbolAdd,
    boundedSymbolMul, u.symbol_supported hu ξ hx, w.symbol_supported hw ξ hx,
    k.symbol_supported hk ξ hx, zero_mul, add_zero, sub_zero]

theorem radialThreeWeightReference_mul_projection_isHilbertSchmidt
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (u w k : CompactRadialProfile) {v t : ℝ}
    (hu : v + u.radius ≤ t) (hw : v + w.radius ≤ t) (hk : v + k.radius ≤ t) :
    IsHilbertSchmidt (radialThreeWeightReference v u w k * positionProjection Ω) := by
  rw [← radialThreeWeightReferenceSymbol_operator]
  apply positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite
  apply boundedSymbol_norm_sq_integrable_of_support _
    (frozenFrequencyRadius 0 ((d : ℝ) / 2) t)
  intro ξ hξ
  exact radialThreeWeightReferenceSymbol_supported u w k hu hw hk ξ
    (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)

theorem radialThreeWeightReference_classical_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (u w k : CompactRadialProfile) {v t : ℝ}
    (hu : v + u.radius ≤ t) (hw : v + w.radius ≤ t) (hk : v + k.radius ≤ t) :
    IsTraceClass (positionProjection Ω *
      cfc (fun z : ℂ => f z.re) (radialThreeWeightReference v u w k) *
        positionProjection Ω) ∧
    operatorTrace (positionProjection Ω *
      cfc (fun z : ℂ => f z.re) (radialThreeWeightReference v u w k) *
        positionProjection Ω) =
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ : Point d, f (radialThreeWeightClassicalValue v u w k ξ) := by
  obtain ⟨b, hb⟩ := smoothTest_bounded hf hcomp
  rw [← radialThreeWeightReferenceSymbol_operator]
  have h := boundedSymbolRealTest_position_trace Ω hfinite
    (radialThreeWeightReferenceSymbol v u w k) f hf.continuous hf₀ b hb
    (frozenFrequencyRadius 0 ((d : ℝ) / 2) t)
    (radialThreeWeightReferenceSymbol_supported u w k hu hw hk)
  simpa only [radialThreeWeightReferenceSymbol_value, Complex.ofReal_re] using h

theorem radialThreeWeight_budgets (T v : ℝ) (u w k : CompactRadialProfile) :
    threeWeightDefectBudget (u.letter (d := d) T v) (w.letter T v) (k.letter T v)
      (Real.sqrt (radialDampedSquareConstant T u u)) =
        radialThreeWeightDefectConstant T u w k ∧
    threeWeightReferenceBudget (u.letter (d := d) T v) (w.letter T v) (k.letter T v) =
      radialThreeWeightCommutatorConstant T u w k := by
  exact ⟨rfl, rfl⟩

theorem radialThreeWeightReference_commutator_control
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (u w k : CompactRadialProfile) {v t T : ℝ}
    (hu : v + u.radius ≤ t) (hw : v + w.radius ≤ t) (hk : v + k.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    IsHilbertSchmidt (radialThreeWeightReference v u w k * positionProjection Ω -
      positionProjection Ω * radialThreeWeightReference v u w k) ∧
    hilbertSchmidtNorm (radialThreeWeightReference v u w k * positionProjection Ω -
      positionProjection Ω * radialThreeWeightReference v u w k) ≤
        radialThreeWeightCommutatorConstant T u w k *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have h := threeWeight_reference_commutator_control (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (u.letter T v) (w.letter T v) (k.letter T v)
    (u.letter_controlled Ω hfinite hpos hd hu ht htT hp)
    (w.letter_controlled Ω hfinite hpos hd hw ht htT hp)
    (k.letter_controlled Ω hfinite hpos hd hk ht htT hp)
  rw [(radialThreeWeight_budgets T v u w k).2] at h
  exact h

theorem radialThreeWeightNumerator_twoDefect_control
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (u w k : CompactRadialProfile) {v t T : ℝ}
    (hu : v + u.radius ≤ t) (hw : v + w.radius ≤ t) (hk : v + k.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let A := radialThreeWeightNumerator Ω v u w k τ hτ
    let b := radialThreeWeightReference v u w k
    let P := positionProjection Ω
    IsHilbertSchmidt (A * P - P * b) ∧ IsHilbertSchmidt (A * (1 - P)) ∧
      hilbertSchmidtNorm (A * P - P * b) + hilbertSchmidtNorm (A * (1 - P)) ≤
        (2 * radialThreeWeightDefectConstant T u w k +
          radialThreeWeightCommutatorConstant T u w k) *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hL := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd u u hu hu ht htT hp hτ
  have h := threeWeight_twoDefect_control (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (norm_positionComplement_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (u.letter T v) (w.letter T v) (k.letter T v)
    (u.letter_controlled Ω hfinite hpos hd hu ht htT hp)
    (w.letter_controlled Ω hfinite hpos hd hw ht htT hp)
    (k.letter_controlled Ω hfinite hpos hd hk ht htT hp) hL.1 hL.2
  dsimp only at h
  rw [(radialThreeWeight_budgets T v u w k).1,
    (radialThreeWeight_budgets T v u w k).2] at h
  exact h

set_option maxHeartbeats 800000 in
theorem radialThreeWeightNumerator_cyclic_taylor {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (u w k : CompactRadialProfile) {v t T : ℝ}
    (hu : v + u.radius ≤ t) (hw : v + w.radius ≤ t) (hk : v + k.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let A := radialThreeWeightNumerator Ω v u w k τ hτ
    let b := radialThreeWeightReference v u w k
    IsTraceClass (cfc (fun z : ℂ => f z.re) A) ∧
      ‖(operatorTrace (cfc (fun z : ℂ => f z.re) A) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ : Point d, f (radialThreeWeightClassicalValue v u w k ξ)) -
        operatorTrace (relativeCyclicLinearTerm (positionProjection Ω) A b f)‖ ≤
      43 * smoothTraceFourierConstant f *
        (2 * radialThreeWeightDefectConstant T u w k +
          radialThreeWeightCommutatorConstant T u w k) ^ 2 *
            relativeHeatMass Ω hfinite := by
  dsimp only
  have hdef := radialThreeWeightNumerator_twoDefect_control Ω hfinite hpos hd
    u w k hu hw hk ht htT hp τ hτ
  have hA := radialThreeWeightNumerator_selfAdjoint Ω v u w k τ hτ
  have hb := radialThreeWeightReference_selfAdjoint (d := d) v u w k
  have hbP := radialThreeWeightReference_mul_projection_isHilbertSchmidt
    Ω hfinite u w k hu hw hk
  have hcorn := localizedGenerator_corner_control (positionProjection_selfAdjoint Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω) hA hb hbP hdef.1 hdef.2.1
  have hfa := smoothCfc_hilbertSchmidt_isTraceClass hf hcomp hf₀ hf' hA hcorn.1
  have hclassic := radialThreeWeightReference_classical_trace hf hcomp hf₀
    Ω hfinite u w k hu hw hk
  have h := smoothRelativeCorner_twoDefect_trace_bound hf hcomp hf₀ hf'
    (positionProjection_selfAdjoint Ω) (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) hA hb hbP hdef.1 hdef.2.1
  rw [operatorTrace_sub_traceClass hfa hclassic.1, hclassic.2] at h
  refine ⟨hfa, h.2.2.trans ?_⟩
  calc
    _ ≤ 43 * smoothTraceFourierConstant f *
        ((2 * radialThreeWeightDefectConstant T u w k +
          radialThreeWeightCommutatorConstant T u w k) *
            Real.sqrt (relativeHeatMass Ω hfinite)) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg (hilbertSchmidtNorm_nonneg _)
          (hilbertSchmidtNorm_nonneg _)) hdef.2.2 2)
        (mul_nonneg (by norm_num) (smoothTraceFourierConstant_nonneg f))
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (relativeHeatMass_nonneg Ω hfinite hpos hd)]
      ring

end HighDimensionalNeumannPolya
