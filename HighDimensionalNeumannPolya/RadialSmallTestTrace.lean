module

public import HighDimensionalNeumannPolya.RadialThreeWeightComparison
public import HighDimensionalNeumannPolya.SmallMultiplierSingleDampedTrace

/-!
A small smooth test gives a small relative trace for the actual radial
numerator. The constant is independent of dimension, domain and damping
time. The profiles, and hence the constant, precede the test.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def radialSmallTestLinearConstant (T : ℝ) (u w k : CompactRadialProfile) : ℝ :=
  radialTraceBudget T [w, u] + radialTraceBudget T [u, w] +
    radialTraceBudget T [u, k, u] +
    radialThreeWeightCommutatorConstant T u w k ^ 2 +
    radialDampedSingleConstant T u u +
    radialThreeWeightCommutatorConstant T u w k *
      Real.sqrt (radialDampedSquareConstant T u u)

def radialSmallTestTraceConstant (T : ℝ) (u w k : CompactRadialProfile) : ℝ :=
  43 * (2 * radialThreeWeightDefectConstant T u w k +
    radialThreeWeightCommutatorConstant T u w k) ^ 2 +
    radialSmallTestLinearConstant T u w k

theorem radialSmallTestLinearConstant_nonneg (T : ℝ) (u w k : CompactRadialProfile) :
    0 ≤ radialSmallTestLinearConstant T u w k :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (radialTraceBudget_nonneg T _) (radialTraceBudget_nonneg T _))
    (radialTraceBudget_nonneg T _)) (sq_nonneg _))
    (radialDampedSingleConstant_nonneg T u u))
    (mul_nonneg (radialThreeWeightCommutatorConstant_nonneg T u w k) (Real.sqrt_nonneg _))

theorem radialSmallTestTraceConstant_nonneg (T : ℝ) (u w k : CompactRadialProfile) :
    0 ≤ radialSmallTestTraceConstant T u w k :=
  add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (radialSmallTestLinearConstant_nonneg T u w k)

variable {d : ℕ}

def radialSmallTestDerivativeLetter (T v : ℝ) (u w k : CompactRadialProfile)
    (η : ℝ≥0) (f : ℝ → ℂ) : ProjectionLetter (FreeL2 d) where
  operator := cfc (fun z : ℂ => deriv f z.re) (radialThreeWeightReference v u w k)
  bound := η
  commutatorBound := Real.toNNReal ((η : ℝ) * radialThreeWeightCommutatorConstant T u w k)

theorem radialSmallTestDerivativeLetter_commutatorBound (T v : ℝ)
    (u w k : CompactRadialProfile) (η : ℝ≥0) (f : ℝ → ℂ) :
    ((radialSmallTestDerivativeLetter (d := d) T v u w k η f).commutatorBound : ℝ) =
      (η : ℝ) * radialThreeWeightCommutatorConstant T u w k :=
  Real.coe_toNNReal _ (mul_nonneg η.coe_nonneg
    (radialThreeWeightCommutatorConstant_nonneg T u w k))

theorem radialSmallTestDerivativeLetter_controlled {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (η : ℝ≥0) (hη : ∀ x, ‖deriv f x‖ ≤ η) (hFourier : smoothTraceFourierConstant f ≤ η)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (u w k : CompactRadialProfile) {v t T : ℝ}
    (hu : v + u.radius ≤ t) (hw : v + w.radius ≤ t) (hk : v + k.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
      (radialSmallTestDerivativeLetter T v u w k η f) := by
  have hcomm := radialThreeWeightReference_commutator_control Ω hfinite hpos hd
    u w k hu hw hk ht htT hp
  have hb := radialThreeWeightReference_selfAdjoint (d := d) v u w k
  have hfderiv := (contDiff_infty_iff_deriv.mp hf).2
  have hF := smoothCfc_intertwiner_control hfderiv hcomp.deriv hf' hb hb
    (positionProjection Ω) hcomm.1
  refine ⟨?_, hF.1, ?_⟩
  · change ‖cfc (fun z : ℂ => deriv f z.re) (radialThreeWeightReference v u w k)‖ ≤ η
    rw [← radialThreeWeightReferenceSymbol_operator,
      boundedSymbolRealTest_cfc _ _ hfderiv.continuous η hη]
    exact BoundedSymbol.norm_operator_le _ _
  · rw [radialSmallTestDerivativeLetter_commutatorBound]
    have hn : hilbertSchmidtNorm _ ≤ smoothTraceFourierConstant f *
        hilbertSchmidtNorm (radialThreeWeightReference v u w k * positionProjection Ω -
          positionProjection Ω * radialThreeWeightReference v u w k) := hF.2
    exact (hn.trans (mul_le_mul_of_nonneg_left hcomm.2
      (smoothTraceFourierConstant_nonneg f))).trans
      ((mul_le_mul_of_nonneg_right hFourier
        (mul_nonneg (radialThreeWeightCommutatorConstant_nonneg T u w k)
          (Real.sqrt_nonneg _))).trans_eq (by ring))

set_option maxHeartbeats 800000 in
theorem radialThreeWeightNumerator_small_linear_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (η : ℝ≥0) (hη : ∀ x, ‖deriv f x‖ ≤ η) (hFourier : smoothTraceFourierConstant f ≤ η)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (u w k : CompactRadialProfile) {v t T : ℝ}
    (hu : v + u.radius ≤ t) (hw : v + w.radius ≤ t) (hk : v + k.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let A := radialThreeWeightNumerator Ω v u w k τ hτ
    let b := radialThreeWeightReference v u w k
    IsTraceClass (relativeCyclicLinearTerm (positionProjection Ω) A b f) ∧
      ‖operatorTrace (relativeCyclicLinearTerm (positionProjection Ω) A b f)‖ ≤
        (η : ℝ) * radialSmallTestLinearConstant T u w k * relativeHeatMass Ω hfinite := by
  dsimp only
  let fl := radialSmallTestDerivativeLetter (d := d) T v u w k η f
  have hfl := radialSmallTestDerivativeLetter_controlled hf hcomp hf' η hη hFourier
    Ω hfinite hpos hd u w k hu hw hk ht htT hp
  have hL := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd u u hu hu ht htT hp hτ
  let m := boundedSymbolRealTest (radialThreeWeightReferenceSymbol (d := d) v u w k)
    (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable η hη
  have hm : fl.operator = m.operator volume := by
    dsimp only [fl, radialSmallTestDerivativeLetter]
    rw [← radialThreeWeightReferenceSymbol_operator]
    exact boundedSymbolRealTest_cfc _ _ (contDiff_infty_iff_deriv.mp hf).2.continuous η hη
  have hs := radialDamped_weighted_projection_trace_le Ω hfinite hpos hd m u u hu hu ht htT hp hτ
  rw [← hm] at hs
  have h := threeWeight_cyclic_linear_trace_le (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) fl
    (u.letter T v) (w.letter T v) (k.letter T v) hfl
    (u.letter_controlled Ω hfinite hpos hd hu ht htT hp)
    (w.letter_controlled Ω hfinite hpos hd hw ht htT hp)
    (k.letter_controlled Ω hfinite hpos hd hk ht htT hp) hL.1 hL.2 hs.1 hs.2
  have hbudget : threeWeightCyclicTraceBudget fl (u.letter T v) (w.letter T v)
      (k.letter T v) =
        (η : ℝ) * (radialTraceBudget T [w, u] + radialTraceBudget T [u, w] +
          radialTraceBudget T [u, k, u] +
            radialThreeWeightCommutatorConstant T u w k ^ 2) := by
    have hc := radialSmallTestDerivativeLetter_commutatorBound (d := d) T v u w k η f
    change (fl.commutatorBound : ℝ) = _ at hc
    dsimp only [threeWeightCyclicTraceBudget, projectionTraceBudget]
    rw [hc]
    dsimp only [fl, radialSmallTestDerivativeLetter, CompactRadialProfile.letter,
      symbolProjectionLetter, CompactRadialProfile.symbol, radialWeightSymbol,
      radialTraceBudget, radialCommutatorBudget, radialProductBudget,
      projectionCommutatorBudget, projectionProductBudget,
      radialThreeWeightCommutatorConstant]
    ring
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [hbudget]
  have hc := radialSmallTestDerivativeLetter_commutatorBound (d := d) T v u w k η f
  change (fl.commutatorBound : ℝ) = _ at hc
  rw [hc]
  change (_ + (η : ℝ) * radialDampedSingleConstant T u u + _) *
    relativeHeatMass Ω hfinite = _
  unfold radialSmallTestLinearConstant
  ring

set_option maxHeartbeats 800000 in
theorem radialThreeWeightNumerator_small_relative_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (η : ℝ≥0) (hη : ∀ x, ‖deriv f x‖ ≤ η) (hFourier : smoothTraceFourierConstant f ≤ η)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (u w k : CompactRadialProfile) {v t T : ℝ}
    (hu : v + u.radius ≤ t) (hw : v + w.radius ≤ t) (hk : v + k.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let A := radialThreeWeightNumerator Ω v u w k τ hτ
    IsTraceClass (cfc (fun z : ℂ => f z.re) A) ∧
      ‖operatorTrace (cfc (fun z : ℂ => f z.re) A) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ : Point d, f (radialThreeWeightClassicalValue v u w k ξ)‖ ≤
        (η : ℝ) * radialSmallTestTraceConstant T u w k * relativeHeatMass Ω hfinite := by
  dsimp only
  have hTaylor := radialThreeWeightNumerator_cyclic_taylor hf hcomp hf₀ hf'
    Ω hfinite hpos hd u w k hu hw hk ht htT hp τ hτ
  have hLinear := radialThreeWeightNumerator_small_linear_trace hf hcomp hf' η hη hFourier
    Ω hfinite hpos hd u w k hu hw hk ht htT hp τ hτ
  refine ⟨hTaylor.1, ?_⟩
  let e := operatorTrace (cfc (fun z : ℂ => f z.re)
    (radialThreeWeightNumerator Ω v u w k τ hτ)) -
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ : Point d, f (radialThreeWeightClassicalValue v u w k ξ)
  let l := operatorTrace (relativeCyclicLinearTerm (positionProjection Ω)
    (radialThreeWeightNumerator Ω v u w k τ hτ)
    (radialThreeWeightReference v u w k) f)
  have htri : ‖e‖ ≤ ‖e - l‖ + ‖l‖ := by
    simpa only [sub_add_cancel] using norm_add_le (e - l) l
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hsmall : 43 * smoothTraceFourierConstant f *
      (2 * radialThreeWeightDefectConstant T u w k +
        radialThreeWeightCommutatorConstant T u w k) ^ 2 *
          relativeHeatMass Ω hfinite ≤
      (η : ℝ) * (43 * (2 * radialThreeWeightDefectConstant T u w k +
        radialThreeWeightCommutatorConstant T u w k) ^ 2) *
          relativeHeatMass Ω hfinite := by
    nlinarith only [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 43)
      (sq_nonneg (2 * radialThreeWeightDefectConstant T u w k +
        radialThreeWeightCommutatorConstant T u w k))) hB,
      mul_le_mul_of_nonneg_right hFourier (mul_nonneg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 43) (sq_nonneg
          (2 * radialThreeWeightDefectConstant T u w k +
            radialThreeWeightCommutatorConstant T u w k))) hB)]
  exact ((htri.trans (add_le_add (hTaylor.2.trans hsmall) hLinear.2))).trans_eq
    (by unfold radialSmallTestTraceConstant; ring)

end HighDimensionalNeumannPolya
