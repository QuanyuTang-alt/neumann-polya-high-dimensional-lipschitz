module

public import HighDimensionalNeumannPolya.RawConvexIncrementWords
public import HighDimensionalNeumannPolya.MarkedFunctionalCommutator

/-!
The smooth derivative of the literal raw reference and its weighted
position commutators. Every merge preserves a positive increment power.
All bounds require only d >= 4, independently of the radial cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def rawReferenceNormBound (R : ℝ) : ℝ :=
  rawWordProductBudget R [fixedLowXXRootPowers, fixedLowXRootPowers] +
    rawWordProductBudget R [fixedLowXRootPowers, fixedLowXXRootPowers] +
      rawWordProductBudget R
        [fixedLowXRootPowers, fixedLowXSquarePowers, fixedLowXRootPowers]

theorem rawReferenceNormBound_nonneg {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ rawReferenceNormBound R := by
  have hb (z) := (rawCoefficientNormBound_pos (by positivity : 0 ≤ 2 * R) z).le
  simp only [rawReferenceNormBound, rawWordProductBudget, mul_one]
  exact add_nonneg (add_nonneg (mul_nonneg (hb _) (hb _)) (mul_nonneg (hb _) (hb _)))
    (mul_nonneg (hb _) (mul_nonneg (hb _) (hb _)))

theorem cutoffPolynomial_rawReferenceNorm :
    CutoffPolynomialBound rawReferenceNormBound :=
  ((cutoffPolynomial_rawWordProduct _).add
    (cutoffPolynomial_rawWordProduct _)).add (cutoffPolynomial_rawWordProduct _)

def rawReferenceDerivativeCommutatorConstant (a : ℝ) (ha : 0 < a)
    (R : ℝ) (f : ℝ → ℂ) : ℝ :=
  smoothTraceFourierConstant f * rawConvexReferenceCommutatorConstant a ha R

theorem rawReferenceDerivativeCommutatorConstant_nonneg {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (f : ℝ → ℂ) :
    0 ≤ rawReferenceDerivativeCommutatorConstant a ha R f := by
  unfold rawReferenceDerivativeCommutatorConstant
  apply mul_nonneg (smoothTraceFourierConstant_nonneg f)
  have hb (z) := (rawCoefficientNormBound_pos (by positivity : 0 ≤ 2 * R) z).le
  have hc (z) : 0 ≤ rawCoefficientCommutatorBound a ha z := Real.sqrt_nonneg _
  unfold rawConvexReferenceCommutatorConstant
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (hb _) (hc _)) (mul_nonneg (hc _) (hb _))))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hb _)) (hb _)) (hc _)))
    (mul_nonneg (sq_nonneg _) (hc _))

theorem cutoffPolynomial_rawReferenceDerivativeCommutator (a : ℝ) (ha : 0 < a)
    (f : ℝ → ℂ) :
    CutoffPolynomialBound (fun R => rawReferenceDerivativeCommutatorConstant a ha R f) :=
  (CutoffPolynomialBound.const _).mul (cutoffPolynomial_rawConvexReferenceCommutator a ha)

def rawIncrementReferenceConstant (a : ℝ) (ha : 0 < a) (z : RawIncrementPowers) : ℝ :=
  let C := rawIncrementCommutatorConstant a ha
  C ((z.advance fixedLowXXRootPowers).advance fixedLowXRootPowers) +
    C ((z.advance fixedLowXRootPowers).advance fixedLowXXRootPowers) +
      C (((z.advance fixedLowXRootPowers).advance fixedLowXSquarePowers).advance
        fixedLowXRootPowers)

def rawIncrementWeightedReferenceConstant (a : ℝ) (ha : 0 < a)
    (R : ℝ) (z : RawIncrementPowers) : ℝ :=
  rawIncrementReferenceConstant a ha z +
    rawReferenceNormBound R * rawIncrementCommutatorConstant a ha z

def rawIncrementDerivativeConstant (a : ℝ) (ha : 0 < a) (R : ℝ)
    (z : RawIncrementPowers) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  (q : ℝ) * rawIncrementCommutatorConstant a ha z +
    smoothTraceFourierConstant f * rawIncrementWeightedReferenceConstant a ha R z

theorem rawIncrementWeightedReferenceConstant_nonneg {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (z : RawIncrementPowers) :
    0 ≤ rawIncrementWeightedReferenceConstant a ha R z :=
  add_nonneg (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))
    (mul_nonneg (rawReferenceNormBound_nonneg hR) (Real.sqrt_nonneg _))

theorem rawIncrementDerivativeConstant_nonneg {a R : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (z : RawIncrementPowers) (q : ℝ≥0) (f : ℝ → ℂ) :
    0 ≤ rawIncrementDerivativeConstant a ha R z q f :=
  add_nonneg (mul_nonneg q.coe_nonneg (Real.sqrt_nonneg _))
    (mul_nonneg (smoothTraceFourierConstant_nonneg f)
      (rawIncrementWeightedReferenceConstant_nonneg ha hR z))

theorem cutoffPolynomial_rawIncrementDerivative (a : ℝ) (ha : 0 < a)
    (z : RawIncrementPowers) (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffPolynomialBound (fun R => rawIncrementDerivativeConstant a ha R z q f) :=
  (CutoffPolynomialBound.const _).add ((CutoffPolynomialBound.const _).mul
    ((CutoffPolynomialBound.const _).add
      (cutoffPolynomial_rawReferenceNorm.mul (CutoffPolynomialBound.const _))))

variable {d : ℕ}

theorem rawReferenceDerivative_symbol_data {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf' : deriv f 0 = 0) (q : ℝ≥0)
    (hq : ∀ x, ‖deriv f x‖ ≤ q) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    {a : ℝ} (ha : 0 < a) (R s : ℝ) :
    let F := cfc (fun z : ℂ => deriv f z.re) (rawConvexReference (d := d) ha R s)
    ∃ m : BoundedSymbol (Point d), F = m.operator volume ∧ m.bound = q ∧
      (∀ ξ, (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0 : ℝ) < ‖ξ‖ →
        m.symbol ξ = 0) ∧ IsHilbertSchmidt (F * positionProjection Ω) := by
  let bs := rawConvexReferenceSymbol (d := d) ha R s
  let m := boundedSymbolRealTest bs (deriv f)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable q hq
  have hn : cfc (fun z : ℂ => deriv f z.re) (rawConvexReference ha R s) =
      m.operator volume := by
    rw [← rawConvexReferenceSymbol_operator]
    exact boundedSymbolRealTest_cfc bs (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous q hq
  have hm (ξ : Point d)
      (hξ : (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0 : ℝ) < ‖ξ‖) :
      m.symbol ξ = 0 := by
    change deriv f (bs.symbol ξ).re = 0
    rw [rawConvexReferenceSymbol_supported ha R s ξ hξ, Complex.zero_re, hf']
  dsimp only
  refine ⟨m, hn, rfl, hm, ?_⟩
  rw [hn]
  exact supportedSymbol_position_isHilbertSchmidt Ω hfinite m
    (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0) hm

theorem rawReferenceDerivative_commutator_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    let P := positionProjection Ω
    let F := cfc (fun z : ℂ => deriv f z.re) (rawConvexReference (d := d) ha R s)
    IsHilbertSchmidt (F * P - P * F) ∧ hilbertSchmidtNorm (F * P - P * F) ≤
      rawReferenceDerivativeCommutatorConstant a ha R f *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hb := rawConvexReference_commutator_control Ω hfinite hpos hd ha hR hs hs1
  have h := smoothCfc_intertwiner_control (contDiff_infty_iff_deriv.mp hf).2 hcomp.deriv hf'
    (rawConvexReference_selfAdjoint ha R s) (rawConvexReference_selfAdjoint ha R s)
    (positionProjection Ω) hb.1
  dsimp only
  exact ⟨h.1, (h.2.trans (mul_le_mul_of_nonneg_left hb.2
    (smoothTraceFourierConstant_nonneg f))).trans_eq (by
      dsimp only [rawReferenceDerivativeCommutatorConstant, smoothTraceFourierConstant]; ring)⟩

theorem norm_rawConvexReference_le {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖rawConvexReference (d := d) ha R s‖ ≤ rawReferenceNormBound R := by
  let w (z : FixedProductPowers) :=
    rawConvexBoundedSymbol (d := d) ha hR hs hs1 ⟨z, 1, 0⟩ (by norm_num)
  let u := w fixedLowXRootPowers
  let v := w fixedLowXXRootPowers
  let k := w fixedLowXSquarePowers
  let m := boundedSymbolSub (boundedSymbolAdd (boundedSymbolMul v u) (boundedSymbolMul u v))
    (boundedSymbolMul (boundedSymbolMul u k) u)
  have he : m.operator volume = rawConvexReference ha R s := by
    simp only [m, boundedSymbolSub_operator, boundedSymbolAdd_operator,
      boundedSymbolMul_operator, u, v, k, w, rawConvexBoundedSymbol_operator,
      rawConvexCoefficientOperator_symbol, rawConvexReference, threeWeightReference]
  rw [← he]
  exact (m.norm_operator_le volume).trans_eq (by
    simp only [m, boundedSymbolSub, boundedSymbolAdd, boundedSymbolMul, u, v, k, w,
      rawConvexBoundedSymbol, rawReferenceNormBound, rawWordProductBudget, NNReal.coe_add,
      mul_one]
    change (rawCoefficientNormBound (2 * R) fixedLowXXRootPowers *
        rawCoefficientNormBound (2 * R) fixedLowXRootPowers) +
      (rawCoefficientNormBound (2 * R) fixedLowXRootPowers *
        rawCoefficientNormBound (2 * R) fixedLowXXRootPowers) +
      (rawCoefficientNormBound (2 * R) fixedLowXRootPowers *
        rawCoefficientNormBound (2 * R) fixedLowXSquarePowers *
        rawCoefficientNormBound (2 * R) fixedLowXRootPowers) = _
    ring)

theorem rawReference_increment_weighted_commutator_control
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : RawIncrementPowers) :
    let P := positionProjection Ω
    let b := rawConvexReference (d := d) ha R s
    let M := (rawConvexSupportedSymbol (d := d) ha R s z.val).operator volume
    IsHilbertSchmidt ((b * P - P * b) * M) ∧
      hilbertSchmidtNorm ((b * P - P * b) * M) ≤
        fixedProductMarkGain 0 .highX (2 * (R - 1)) *
          rawIncrementWeightedReferenceConstant a ha R z *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  let P := positionProjection Ω
  let b := rawConvexReference (d := d) ha R s
  let M (v : RawIncrementPowers) := (rawConvexSupportedSymbol (d := d) ha R s v.val).operator volume
  let w (u : FixedProductPowers) := rawConvexCoefficientOperator (d := d) ha R u s
  have hm (v : RawIncrementPowers) (u : FixedProductPowers) : M v * w u = M (v.advance u) := by
    dsimp only [M, w, RawIncrementPowers.advance]
    rw [← rawConvexCoefficientOperator_symbol]
    exact rawConvexSupportedSymbol_mul_letter ha R s v.val u
  have hc := rawIncrement_commutator_control Ω hfinite hpos hd ha hR hs hs1
  have he : M z * b =
      M ((z.advance fixedLowXXRootPowers).advance fixedLowXRootPowers) +
        M ((z.advance fixedLowXRootPowers).advance fixedLowXXRootPowers) -
          M (((z.advance fixedLowXRootPowers).advance fixedLowXSquarePowers).advance
            fixedLowXRootPowers) := by
    change M z * threeWeightReference (w fixedLowXRootPowers) (w fixedLowXXRootPowers)
      (w fixedLowXSquarePowers) = _
    simp only [threeWeightReference, mul_add, mul_sub, ← mul_assoc, hm]
  have h₁ := hc ((z.advance fixedLowXXRootPowers).advance fixedLowXRootPowers)
  have h₂ := hc ((z.advance fixedLowXRootPowers).advance fixedLowXXRootPowers)
  have h₃ := hc (((z.advance fixedLowXRootPowers).advance fixedLowXSquarePowers).advance
    fixedLowXRootPowers)
  have hec : M z * b * P - P * M z * b =
      (M ((z.advance fixedLowXXRootPowers).advance fixedLowXRootPowers) * P -
        P * M ((z.advance fixedLowXXRootPowers).advance fixedLowXRootPowers)) +
      (M ((z.advance fixedLowXRootPowers).advance fixedLowXXRootPowers) * P -
        P * M ((z.advance fixedLowXRootPowers).advance fixedLowXXRootPowers)) -
      (M (((z.advance fixedLowXRootPowers).advance fixedLowXSquarePowers).advance
        fixedLowXRootPowers) * P -
        P * M (((z.advance fixedLowXRootPowers).advance fixedLowXSquarePowers).advance
          fixedLowXRootPowers)) := by
    rw [mul_assoc P, he]
    simp only [add_mul, sub_mul, mul_add, mul_sub]
    abel
  have hMb : IsHilbertSchmidt (M z * b * P - P * M z * b) :=
    hec ▸ (h₁.1.add h₂.1).sub h₃.1
  have hnMb : hilbertSchmidtNorm (M z * b * P - P * M z * b) ≤
      fixedProductMarkGain 0 .highX (2 * (R - 1)) * rawIncrementReferenceConstant a ha z *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [hec]
    exact ((hilbertSchmidtNorm_sub_le (h₁.1.add h₂.1) h₃.1).trans
      (add_le_add (hilbertSchmidtNorm_add_le h₁.1 h₂.1) le_rfl)).trans
      ((add_le_add (add_le_add h₁.2 h₂.2) h₃.2).trans_eq (by
        dsimp only [rawIncrementReferenceConstant]; ring))
  have hbm : b * M z = M z * b := by
    rw [show b = (rawConvexReferenceSymbol ha R s).operator volume from
      (rawConvexReferenceSymbol_operator ha R s).symm]
    exact boundedSymbol_operator_mul_comm volume _ _
  exact weighted_commutator_control hbm (norm_rawConvexReference_le ha hR hs hs1)
    (hc z).1 (hc z).2 hMb hnMb

theorem rawReference_increment_derivative_commutator_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : RawIncrementPowers) :
    let P := positionProjection Ω
    let b := rawConvexReference (d := d) ha R s
    let M := (rawConvexSupportedSymbol (d := d) ha R s z.val).operator volume
    let F := cfc (fun w : ℂ => deriv f w.re) b
    IsHilbertSchmidt (M * F * P - P * M * F) ∧
      hilbertSchmidtNorm (M * F * P - P * M * F) ≤
        fixedProductMarkGain 0 .highX (2 * (R - 1)) *
          rawIncrementDerivativeConstant a ha R z q f *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  let b := rawConvexReference (d := d) ha R s
  let m := rawConvexSupportedSymbol (d := d) ha R s z.val
  let bs := rawConvexReferenceSymbol (d := d) ha R s
  let F := cfc (fun w : ℂ => deriv f w.re) b
  let n := boundedSymbolRealTest bs (deriv f)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable q hq
  have hn : F = n.operator volume := by
    dsimp only [F, b]
    rw [← rawConvexReferenceSymbol_operator]
    exact boundedSymbolRealTest_cfc bs (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous q hq
  have hbm : b * m.operator volume = m.operator volume * b := by
    rw [show b = bs.operator volume from (rawConvexReferenceSymbol_operator ha R s).symm]
    exact boundedSymbol_operator_mul_comm volume _ _
  have hfm : F * m.operator volume = m.operator volume * F := by
    rw [hn]
    exact boundedSymbol_operator_mul_comm volume _ _
  have hM := rawIncrement_commutator_control Ω hfinite hpos hd ha hR hs hs1 z
  have hC := rawReference_increment_weighted_commutator_control Ω hfinite hpos hd ha hR hs hs1 z
  have hnF : ‖F‖ ≤ q := by
    rw [hn]
    exact n.norm_operator_le volume
  exact smoothCfc_marked_commutator_control (contDiff_infty_iff_deriv.mp hf).2 hcomp.deriv hf'
    (rawConvexReference_selfAdjoint ha R s) hbm hfm hnF
    hM.1 hM.2 hC.1 hC.2

end HighDimensionalNeumannPolya
