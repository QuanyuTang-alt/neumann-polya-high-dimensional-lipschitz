module

public import HighDimensionalNeumannPolya.ConvexMarkedComparison
public import HighDimensionalNeumannPolya.MarkedFunctionalCommutator

/-!
Marked functional commutators of the actual convex free reference.
All merged multipliers retain the increment powers. The smooth
functional calculus estimate uses the localized intertwiner.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem norm_convexReference_le (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    ‖convexReference ε a ha δ t l R hδ hδt hl hR r hr s‖ ≤
      fixedLowXReferenceNormBound δ (2 * R) := by
  rw [← convexReferenceSymbol_operator ε ha hδ hδt hl hR hs hs1 r hr]
  exact (BoundedSymbol.norm_operator_le _ volume).trans_eq (by
    simp only [convexReferenceSymbol, fixedLowXReferenceNormBound, boundedSymbolSub,
      boundedSymbolAdd, boundedSymbolMul, convexRetainedSymbol, NNReal.coe_add,
      fixedLowXProductBudget, mul_one]
    change fixedProductLowXBound δ (2 * R) fixedLowXXRootPowers *
        fixedProductLowXBound δ (2 * R) fixedLowXRootPowers +
      fixedProductLowXBound δ (2 * R) fixedLowXRootPowers *
        fixedProductLowXBound δ (2 * R) fixedLowXXRootPowers +
      fixedProductLowXBound δ (2 * R) fixedLowXRootPowers *
        fixedProductLowXBound δ (2 * R) fixedLowXSquarePowers *
          fixedProductLowXBound δ (2 * R) fixedLowXRootPowers = _
    ring)

def convexRetainedMarkedReferenceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind) (z : ConvexRetainedPowers) : ℝ :=
  let C := convexRetainedMarkedCommutatorConstant ε a ha δ T k
  C ((z.advance fixedLowXXRootPowers).advance fixedLowXRootPowers) +
    C ((z.advance fixedLowXRootPowers).advance fixedLowXXRootPowers) +
      C (((z.advance fixedLowXRootPowers).advance fixedLowXSquarePowers).advance fixedLowXRootPowers)

def convexRetainedMarkedWeightedReferenceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (k : FixedProductMarkKind) (z : ConvexRetainedPowers) : ℝ :=
  convexRetainedMarkedReferenceConstant ε a ha δ T k z +
    fixedLowXReferenceNormBound δ (2 * R) * convexRetainedMarkedCommutatorConstant ε a ha δ T k z

theorem convexRetainedMarkedWeightedReferenceConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    {δ T R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (k : FixedProductMarkKind)
    (z : ConvexRetainedPowers) :
    0 ≤ convexRetainedMarkedWeightedReferenceConstant ε a ha δ T R k z := by
  have h2R : 0 ≤ 2 * R := by positivity
  unfold convexRetainedMarkedWeightedReferenceConstant convexRetainedMarkedReferenceConstant
    fixedLowXReferenceNormBound
  exact add_nonneg (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)) (mul_nonneg (add_nonneg (add_nonneg
      (fixedLowXProductBudget_nonneg hδ h2R _) (fixedLowXProductBudget_nonneg hδ h2R _))
      (fixedLowXProductBudget_nonneg hδ h2R _)) (Real.sqrt_nonneg _))

theorem convexReference_marked_weighted_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : ConvexRetainedPowers) :
    let P := positionProjection Ω
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    let M := (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z).operator volume
    IsHilbertSchmidt ((b * P - P * b) * M) ∧
      hilbertSchmidtNorm ((b * P - P * b) * M) ≤ fixedProductMarkGain ε k H *
        convexRetainedMarkedWeightedReferenceConstant ε a ha δ T R k z *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  let P := positionProjection Ω
  let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
  let M (v : ConvexRetainedPowers) :=
    (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H v).operator volume
  let w (u : FixedProductPowers) := convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr u s
  have hm (v : ConvexRetainedPowers) (u : FixedProductPowers) :
      M v * w u = M (v.advance u) := by
    dsimp only [w]
    rw [← convexLowXOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr u]
    exact convexMarkedRetainedSymbol_mul_letter ε ha hδ hδt hl hR hs hs1 r hr k H v u
  have hmarked (v : ConvexRetainedPowers) : IsHilbertSchmidt (M v * P - P * M v) ∧
      hilbertSchmidtNorm (M v * P - P * M v) ≤ fixedProductMarkGain ε k H *
        convexRetainedMarkedCommutatorConstant ε a ha δ T k v *
          Real.sqrt (relativeHeatMass Ω hfinite) :=
    convexMarkedRetainedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hs hs1 hp r hr R k hH v
  have he : M z * b =
      M ((z.advance fixedLowXXRootPowers).advance fixedLowXRootPowers) +
        M ((z.advance fixedLowXRootPowers).advance fixedLowXXRootPowers) -
          M (((z.advance fixedLowXRootPowers).advance fixedLowXSquarePowers).advance
            fixedLowXRootPowers) := by
    change M z * threeWeightReference (w fixedLowXRootPowers) (w fixedLowXXRootPowers)
      (w fixedLowXSquarePowers) = _
    simp only [threeWeightReference, mul_add, mul_sub, ← mul_assoc, hm]
  have h₁ := hmarked ((z.advance fixedLowXXRootPowers).advance fixedLowXRootPowers)
  have h₂ := hmarked ((z.advance fixedLowXRootPowers).advance fixedLowXXRootPowers)
  have h₃ := hmarked (((z.advance fixedLowXRootPowers).advance fixedLowXSquarePowers).advance
    fixedLowXRootPowers)
  have hecomm : M z * b * P - P * M z * b =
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
    hecomm ▸ (h₁.1.add h₂.1).sub h₃.1
  have hnMb : hilbertSchmidtNorm (M z * b * P - P * M z * b) ≤ fixedProductMarkGain ε k H *
      convexRetainedMarkedReferenceConstant ε a ha δ T k z *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [hecomm]
    exact ((hilbertSchmidtNorm_sub_le (h₁.1.add h₂.1) h₃.1).trans
      (add_le_add (hilbertSchmidtNorm_add_le h₁.1 h₂.1) le_rfl)).trans
      ((add_le_add (add_le_add h₁.2 h₂.2) h₃.2).trans_eq (by
        dsimp only [convexRetainedMarkedReferenceConstant]; ring))
  have hbm : b * M z = M z * b := by
    rw [show b = (convexReferenceSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).operator volume
      from (convexReferenceSymbol_operator ε ha hδ hδt hl hR hs hs1 r hr).symm]
    exact boundedSymbol_operator_mul_comm volume _ _
  exact weighted_commutator_control hbm
    (norm_convexReference_le ε ha hδ hδt hl hR hs hs1 r hr)
    (hmarked z).1 (hmarked z).2 hMb hnMb

def convexRetainedMarkedDerivativeConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (k : FixedProductMarkKind) (z : ConvexRetainedPowers)
    (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  (q : ℝ) * convexRetainedMarkedCommutatorConstant ε a ha δ T k z +
    smoothTraceFourierConstant f * convexRetainedMarkedWeightedReferenceConstant ε a ha δ T R k z

theorem convexRetainedMarkedDerivativeConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    {δ T R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (k : FixedProductMarkKind)
    (z : ConvexRetainedPowers) (q : ℝ≥0) (f : ℝ → ℂ) :
    0 ≤ convexRetainedMarkedDerivativeConstant ε a ha δ T R k z q f :=
  add_nonneg (mul_nonneg q.coe_nonneg (Real.sqrt_nonneg _))
    (mul_nonneg (smoothTraceFourierConstant_nonneg f)
      (convexRetainedMarkedWeightedReferenceConstant_nonneg ε a ha hδ hR k z))

theorem convexReference_marked_derivative_commutator_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : ConvexRetainedPowers) :
    let P := positionProjection Ω
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    let M := (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z).operator volume
    let F := cfc (fun w : ℂ => deriv f w.re) b
    IsHilbertSchmidt (M * F * P - P * M * F) ∧
      hilbertSchmidtNorm (M * F * P - P * M * F) ≤ fixedProductMarkGain ε k H *
        convexRetainedMarkedDerivativeConstant ε a ha δ T R k z q f *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
  let m := convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z
  let bs := convexReferenceSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
  let F := cfc (fun w : ℂ => deriv f w.re) b
  let n := boundedSymbolRealTest bs (deriv f)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable q hq
  have hn : F = n.operator volume := by
    dsimp only [F, b]
    rw [← convexReferenceSymbol_operator ε ha hδ hδt hl hR hs hs1 r hr]
    exact boundedSymbolRealTest_cfc bs (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous q hq
  have hb : bs.operator volume = b := convexReferenceSymbol_operator ε ha hδ hδt hl hR hs hs1 r hr
  have hbm : b * m.operator volume = m.operator volume * b := by
    rw [← hb]
    exact boundedSymbol_operator_mul_comm volume _ _
  have hfm : F * m.operator volume = m.operator volume * F := by
    rw [hn]
    exact boundedSymbol_operator_mul_comm volume _ _
  have hnF : ‖F‖ ≤ q := hn ▸ n.norm_operator_le volume
  have hM := convexMarkedRetainedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt
    htT hl hl2 hs hs1 hp r hr R k hH z
  have hC := convexReference_marked_weighted_commutator_control Ω hfinite hpos hd ε ha hδ hδt
    htT hl hl2 hR hs hs1 hp r hr k hH z
  exact smoothCfc_marked_commutator_control (contDiff_infty_iff_deriv.mp hf).2 hcomp.deriv hf'
    (convexReference_selfAdjoint ε ha hδ hδt hl hR r hr s) hbm hfm hnF hM.1 hM.2 hC.1 hC.2

end HighDimensionalNeumannPolya
