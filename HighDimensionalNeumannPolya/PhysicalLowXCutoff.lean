module

public import HighDimensionalNeumannPolya.FixedProductMarkedWords

/-!
Literal bounded-X truncations. The retained multiplier is unchanged
below R and vanishes above R+1. Its explicit operator bound is independent
of dimension and of the domain, and its removed part is the high-X mark.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalLowXCutoff (ε : ℝ≥0) (t R : ℝ) (f : Point d → ℝ) (y : Point d) : ℝ :=
  f y * (1 - physicalHighMark (physicalXSymbol ε ((d : ℝ) / 2) t) R y)

theorem contDiff_physicalLowXCutoff {ε : ℝ≥0} (t R : ℝ) {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (physicalLowXCutoff ε t R f) :=
  hf.mul (contDiff_const.sub
    (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) R))

theorem PhysicalSupported.lowXCutoff {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hs : PhysicalSupported ε t f) (R : ℝ) :
    PhysicalSupported ε t (physicalLowXCutoff ε t R f) := hs.mul_right _

theorem physicalLowXCutoff_eq (ε : ℝ≥0) (t R : ℝ) (f : Point d → ℝ) (y : Point d)
    (hy : physicalXSymbol ε ((d : ℝ) / 2) t y ≤ R) :
    physicalLowXCutoff ε t R f y = f y := by
  rw [physicalLowXCutoff, physicalHighMark,
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy), sub_zero, mul_one]

theorem physicalLowXCutoff_zero (ε : ℝ≥0) (t R : ℝ) (f : Point d → ℝ) (y : Point d)
    (hy : R + 1 ≤ physicalXSymbol ε ((d : ℝ) / 2) t y) :
    physicalLowXCutoff ε t R f y = 0 := by
  rw [physicalLowXCutoff, physicalHighMark,
    Real.smoothTransition.one_of_one_le (by linarith only [hy]), sub_self, mul_zero]

theorem physicalLowXCutoff_removed (ε : ℝ≥0) (t R : ℝ) (f : Point d → ℝ) :
    (fun y => f y - physicalLowXCutoff ε t R f y) = physicalHighXCutoff ε t (2 * R) f := by
  funext y
  simp only [physicalLowXCutoff, physicalHighXCutoff, physicalHighMark,
    show 2 * R / 2 = R by ring]
  ring

theorem physicalPolynomialControl_lowXMark (ε : ℝ≥0) {t T : ℝ}
    (hT : 0 ≤ T) (htT : t ≤ T) (R : ℝ) :
    PhysicalPolynomialControl (d := d) ε t 1 (highXMarkConstant ε T)
      (fun y => 1 - physicalHighMark (physicalXSymbol ε ((d : ℝ) / 2) t) R y) := by
  have hb := contDiff_physicalHighMark (contDiff_physicalXSymbol (d := d) ε ((d : ℝ) / 2) t) R
  have hc := (physicalPolynomialControl_X (d := d) ε hT htT).highMark
    (contDiff_physicalXSymbol ε _ t) (by positivity) R
  have hK : 1 ≤ highXMarkConstant ε T := by
    unfold highXMarkConstant
    have h := FrozenTrial.transitionDerivativeBound_pos
    exact le_add_of_nonneg_right (by positivity)
  intro e he ξ hx
  have hB := endpointPolynomialBase_one_le ε e ξ
  constructor
  · change |1 - Real.smoothTransition
      (physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) - R)| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)), pow_one]
    have hv : 1 - Real.smoothTransition
        (physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) - R) ≤ 1 :=
      sub_le_self _ (Real.smoothTransition.nonneg _)
    exact hv.trans (by nlinarith only [hK, hB])
  · have hd := (hb.differentiable (by norm_num) (physicalMomentum ξ)).hasFDerivAt.const_sub 1
    rw [hd.fderiv]
    simp only [neg_apply, abs_neg]
    exact (hc e he ξ hx).2

theorem PhysicalPolynomialControl.lowXCutoff {ε : ℝ≥0} {t T C : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C)
    (hc : PhysicalPolynomialControl ε t N C f) (hT : 0 ≤ T) (htT : t ≤ T) (R : ℝ) :
    PhysicalPolynomialControl ε t (N + 1) (2 * C * highXMarkConstant ε T)
      (physicalLowXCutoff ε t R f) :=
  hc.mul hf (contDiff_const.sub
    (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) R)) hC
      (highXMarkConstant_nonneg ε hT) (physicalPolynomialControl_lowXMark ε hT htT R)

def fixedProductLowXBound (δ R : ℝ) (z : FixedProductPowers) : ℝ :=
  (R + 1) ^ z.m * Real.sqrt (R + 1) ^ (z.n + 1) * δ⁻¹ ^ z.j

theorem fixedProductLowXBound_nonneg {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (z : FixedProductPowers) : 0 ≤ fixedProductLowXBound δ R z := by
  unfold fixedProductLowXBound
  positivity

theorem physicalFixedProduct_lowX_bound (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductPowers) (ξ : Point d) :
    |physicalRealSymbol (physicalLowXCutoff ε t R
      (physicalFixedProduct ε a t l r z.m z.n z.j)) ξ| ≤ fixedProductLowXBound δ R z := by
  let x := frozenXSymbol ε ((d : ℝ) / 2) t ξ
  have hxphys : physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) = x :=
    physicalXSymbol_physicalMomentum ε _ t ξ
  have hbound := fixedProductLowXBound_nonneg hδ hR z
  by_cases hx : 0 ≤ x
  · by_cases hhi : R + 1 ≤ x
    · change |physicalLowXCutoff ε t R _ (physicalMomentum ξ)| ≤ _
      rw [physicalLowXCutoff_zero ε t R _ _ (by rwa [hxphys]), abs_zero]
      exact hbound
    · have hxR : x ≤ R + 1 := (lt_of_not_ge hhi).le
      have hk0 : 0 ≤ frozenRootSymbol ε a t ξ := FrozenTrial.cutoffRoot_nonneg a x
      have hk : frozenRootSymbol ε a t ξ ≤ Real.sqrt (R + 1) :=
        (FrozenTrial.cutoffRoot_le_sqrt a x).trans (Real.sqrt_le_sqrt hxR)
      have hi0 := frozenInverseSymbol_nonneg ε ((d : ℝ) / 2) t l r ξ
      have hi := frozenInverseSymbol_le_of_le ε ((d : ℝ) / 2) t l hδ hδt hl r ξ hr
      have hm0 : 0 ≤ 1 - Real.smoothTransition (x - R) :=
        sub_nonneg.mpr (Real.smoothTransition.le_one _)
      have hm : 1 - Real.smoothTransition (x - R) ≤ 1 :=
        sub_le_self _ (Real.smoothTransition.nonneg _)
      change |physicalFixedProduct ε a t l r z.m z.n z.j (physicalMomentum ξ) *
        (1 - Real.smoothTransition
          (physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) - R))| ≤ _
      rw [physicalFixedProduct, hxphys, physicalRootSymbol_physicalMomentum,
        physicalInverseSymbol_physicalMomentum, abs_of_nonneg (by positivity)]
      apply (mul_le_of_le_one_right (by positivity : 0 ≤ x ^ z.m *
        frozenRootSymbol ε a t ξ ^ (z.n + 1) *
          frozenInverseSymbol ε ((d : ℝ) / 2) t l r ξ ^ z.j) hm).trans
      exact mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ hx hxR z.m) (pow_le_pow_left₀ hk0 hk (z.n + 1))
          (pow_nonneg hk0 _) (pow_nonneg (by linarith only [hR]) _))
        (pow_le_pow_left₀ hi0 hi z.j) (pow_nonneg hi0 _)
          (mul_nonneg (pow_nonneg (by linarith only [hR]) _) (pow_nonneg (Real.sqrt_nonneg _) _))
  · have hy : physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) < 0 := by
      rw [hxphys]
      exact lt_of_not_ge hx
    change |physicalLowXCutoff ε t R _ (physicalMomentum ξ)| ≤ _
    rw [(physicalFixedProduct_supported ε ha t l r z.m z.n z.j).lowXCutoff R _ hy, abs_zero]
    exact hbound

def fixedProductLowXSymbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (z : FixedProductPowers) :
    BoundedSymbol (Point d) where
  symbol ξ := (physicalRealSymbol (physicalLowXCutoff ε t R
    (physicalFixedProduct ε a t l r z.m z.n z.j)) ξ : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (contDiff_physicalRealSymbol (contDiff_physicalLowXCutoff t R
      (contDiff_physicalFixedProduct ε ha (hδ.trans_le hδt) hl r hr z.m z.n z.j))).continuous.measurable
  bound := ⟨fixedProductLowXBound δ R z, fixedProductLowXBound_nonneg hδ hR z⟩
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact physicalFixedProduct_lowX_bound ε ha hδ hδt hl hR r hr z ξ

theorem fixedProductLowXSymbol_norm_le (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (z : FixedProductPowers) :
    ‖(fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z).operator volume‖ ≤
      fixedProductLowXBound δ R z :=
  (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z).norm_operator_le volume

end HighDimensionalNeumannPolya
