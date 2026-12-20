module

public import HighDimensionalNeumannPolya.RetainedPowerProducts
public import HighDimensionalNeumannPolya.RetainedSupportEnvelopes

/-!
Literal retained coefficients with arbitrary powers of both cutoffs.
Multiplication adds every power, including the angular cutoff power.
All derivative control constants are independent of the two thresholds.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem retainedGBump_nonneg (G g : ℝ) : 0 ≤ retainedGBump G g :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem retainedGBump_le_one (G g : ℝ) : retainedGBump G g ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

def physicalLowGPower (ε : ℝ≥0) (G : ℝ) (p : ℕ)
    (f : Point d → ℝ) (y : Point d) : ℝ :=
  f y * retainedGBump G (physicalRegularization ε y) ^ p

theorem physicalLowGPower_zero (ε : ℝ≥0) (G : ℝ) (f : Point d → ℝ) :
    physicalLowGPower ε G 0 f = f := by
  funext y
  simp only [physicalLowGPower, pow_zero, mul_one]

theorem physicalLowGPower_succ (ε : ℝ≥0) (G : ℝ) (p : ℕ) (f : Point d → ℝ) :
    physicalLowGPower ε G (p + 1) f =
      fun y => physicalLowGPower ε G p f y * retainedGBump G (physicalRegularization ε y) := by
  funext y
  simp only [physicalLowGPower, pow_succ, mul_assoc]

theorem contDiff_physicalLowGPower {ε : ℝ≥0} (G : ℝ) (p : ℕ)
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (physicalLowGPower ε G p f) :=
  hf.mul ((contDiff_const.sub
    ((Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_physicalRegularization ε).sub contDiff_const))).pow p)

theorem PhysicalSupported.lowGPower {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hs : PhysicalSupported ε t f) (G : ℝ) (p : ℕ) :
    PhysicalSupported ε t (physicalLowGPower ε G p f) := hs.mul_right _

theorem physicalPolynomialControl_lowGMark (ε : ℝ≥0) (t G : ℝ) :
    PhysicalPolynomialControl (d := d) ε t 1 (highGMarkConstant ε)
      (fun y => retainedGBump G (physicalRegularization ε y)) := by
  have hb := contDiff_physicalHighMark (contDiff_physicalRegularization (d := d) ε) G
  have hc := (physicalPolynomialControl_regularization (d := d) ε t).highMark
    (contDiff_physicalRegularization ε) (by positivity) G
  have hK : 1 ≤ highGMarkConstant ε := by
    unfold highGMarkConstant
    exact le_add_of_nonneg_right
      (mul_nonneg FrozenTrial.transitionDerivativeBound_pos.le (by positivity))
  intro e he ξ hx
  constructor
  · rw [abs_of_nonneg (retainedGBump_nonneg _ _), pow_one]
    exact (retainedGBump_le_one _ _).trans
      (by nlinarith only [hK, endpointPolynomialBase_one_le ε e ξ])
  · have hd := (hb.differentiable (by norm_num) (physicalMomentum ξ)).hasFDerivAt.const_sub 1
    change HasFDerivAt (fun y => retainedGBump G (physicalRegularization ε y)) _
      (physicalMomentum ξ) at hd
    rw [hd.fderiv]
    simp only [neg_apply, abs_neg]
    exact (hc e he ξ hx).2

theorem PhysicalPolynomialControl.lowGPower {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C)
    (hc : PhysicalPolynomialControl ε t N C f) (G : ℝ) (p : ℕ) :
    PhysicalPolynomialControl ε t (N + p) (C * (2 * highGMarkConstant ε) ^ p)
      (physicalLowGPower ε G p f) := by
  induction p with
  | zero => simpa only [physicalLowGPower_zero, pow_zero, mul_one, Nat.add_zero] using hc
  | succ p ih =>
    have hb : ContDiff ℝ 1 (fun y : Point d =>
        retainedGBump G (physicalRegularization ε y)) :=
      contDiff_const.sub ((Real.smoothTransition.contDiff (n := 1)).comp
        ((contDiff_physicalRegularization ε).sub contDiff_const))
    have h := ih.mul (contDiff_physicalLowGPower G p hf) hb
      (mul_nonneg hC (pow_nonneg
        (mul_nonneg (by norm_num) (highGMarkConstant_nonneg ε)) p)) (highGMarkConstant_nonneg ε)
      (physicalPolynomialControl_lowGMark ε t G)
    rw [physicalLowGPower_succ]
    convert h using 1
    rw [pow_succ]
    ring

structure RetainedGPowers where
  retained : FixedProductRetainedPowers
  g : ℕ

def RetainedGPowers.combine (z w : RetainedGPowers) : RetainedGPowers :=
  ⟨z.retained.combine w.retained, z.g + w.g⟩

def physicalRetainedGPower (ε : ℝ≥0) (a t l : ℝ) (r : Point d) (R G : ℝ)
    (z : RetainedGPowers) : Point d → ℝ :=
  physicalLowGPower ε G z.g (physicalFixedRetainedProduct ε a t l r R z.retained)

theorem physicalRetainedGPower_zero (ε : ℝ≥0) (a t l : ℝ) (r : Point d) (R G : ℝ)
    (z : FixedProductRetainedPowers) :
    physicalRetainedGPower ε a t l r R G ⟨z, 0⟩ =
      physicalFixedRetainedProduct ε a t l r R z := by
  funext y
  simp only [physicalRetainedGPower, physicalLowGPower, pow_zero, mul_one]

theorem physicalRetainedGPower_one (ε : ℝ≥0) (a t l : ℝ) (r : Point d) (R G : ℝ)
    (z : FixedProductRetainedPowers) :
    physicalRetainedGPower ε a t l r R G ⟨z, 1⟩ =
      physicalRetainedGProduct ε a t l r R G z := by
  funext y
  simp only [physicalRetainedGPower, physicalLowGPower, pow_one, physicalRetainedGProduct]

theorem physicalRetainedGPower_mul (ε : ℝ≥0) (a t l : ℝ) (r : Point d) (R G : ℝ)
    (z w : RetainedGPowers) (y : Point d) :
    physicalRetainedGPower ε a t l r R G z y * physicalRetainedGPower ε a t l r R G w y =
      physicalRetainedGPower ε a t l r R G (z.combine w) y := by
  simp only [physicalRetainedGPower, physicalLowGPower, RetainedGPowers.combine, pow_add]
  rw [← physicalFixedRetainedProduct_mul]
  ring

theorem contDiff_physicalRetainedGPower (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R G : ℝ)
    (z : RetainedGPowers) : ContDiff ℝ 1 (physicalRetainedGPower ε a t l r R G z) :=
  contDiff_physicalLowGPower G z.g
    (contDiff_physicalFixedRetainedProduct ε ha ht hl r hr R z.retained)

theorem physicalRetainedGPower_supported (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (t l : ℝ) (r : Point d) (R G : ℝ) (z : RetainedGPowers) :
    PhysicalSupported ε t (physicalRetainedGPower ε a t l r R G z) :=
  (physicalFixedRetainedProduct_supported ε ha t l r R z.retained).lowGPower G z.g

def retainedGEnvelopeConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : RetainedGPowers) : ℝ :=
  fixedRetainedEnvelopeConstant ε a ha δ T z.retained * (2 * highGMarkConstant ε) ^ z.g

theorem retainedGEnvelopeConstant_nonneg (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (z : RetainedGPowers) :
    0 ≤ retainedGEnvelopeConstant ε a ha δ T z :=
  mul_nonneg (fixedRetainedEnvelopeConstant_nonneg ε ha hδ hT z.retained)
    (pow_nonneg (mul_nonneg (by norm_num) (highGMarkConstant_nonneg ε)) _)

def RetainedGPowers.degree (z : RetainedGPowers) : ℕ :=
  z.retained.powers.m + (z.retained.powers.n + 1) + z.retained.q + z.g

theorem physicalRetainedGPower_control (hd : 4 ≤ d) (ε : ℝ≥0) {a δ t l T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R G : ℝ)
    (z : RetainedGPowers) :
    PhysicalPolynomialControl ε t z.degree (retainedGEnvelopeConstant ε a ha δ T z)
      (physicalRetainedGPower ε a t l r R G z) :=
  (physicalFixedRetainedProduct_control hd ε ha hδ hδt htT hl hl2 r hr R z.retained).lowGPower
    (contDiff_physicalFixedRetainedProduct ε ha (hδ.trans_le hδt) hl r hr R z.retained)
    (fixedRetainedEnvelopeConstant_nonneg ε ha hδ ((hδ.le.trans hδt).trans htT) z.retained)
    G z.g

theorem physicalRetainedGPower_lowX_bound (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (z : RetainedGPowers) (hq : 0 < z.retained.q) (ξ : Point d) :
    |physicalRealSymbol (physicalRetainedGPower ε a t l r R G z) ξ| ≤
      fixedProductLowXBound δ R z.retained.powers := by
  obtain ⟨q, hq'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z.retained.q ≠ 0)
  let b := 1 - physicalHighMark (physicalXSymbol ε ((d : ℝ) / 2) t) R (physicalMomentum ξ)
  have hb0 : 0 ≤ b := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hb1 : b ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hbp : |b ^ q| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hb0 _)]
    exact pow_le_one₀ hb0 hb1
  have hgp : |retainedGBump G (physicalRegularization ε (physicalMomentum ξ)) ^ z.g| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (retainedGBump_nonneg _ _) _)]
    exact pow_le_one₀ (retainedGBump_nonneg _ _) (retainedGBump_le_one _ _)
  have he : physicalRealSymbol (physicalRetainedGPower ε a t l r R G z) ξ =
      physicalRealSymbol (physicalLowXCutoff ε t R
        (physicalFixedProduct ε a t l r z.retained.powers.m z.retained.powers.n
          z.retained.powers.j)) ξ * b ^ q *
            retainedGBump G (physicalRegularization ε (physicalMomentum ξ)) ^ z.g := by
    simp only [physicalRealSymbol, physicalRetainedGPower, physicalLowGPower,
      physicalFixedRetainedProduct, physicalLowXPower, hq', pow_succ, physicalLowXCutoff, b]
    ring
  rw [he, abs_mul, abs_mul]
  calc
    _ ≤ |physicalRealSymbol (physicalLowXCutoff ε t R
        (physicalFixedProduct ε a t l r z.retained.powers.m z.retained.powers.n
          z.retained.powers.j)) ξ| * |b ^ q| :=
      mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hgp
    _ ≤ |physicalRealSymbol (physicalLowXCutoff ε t R
        (physicalFixedProduct ε a t l r z.retained.powers.m z.retained.powers.n
          z.retained.powers.j)) ξ| := mul_le_of_le_one_right (abs_nonneg _) hbp
    _ ≤ _ := physicalFixedProduct_lowX_bound ε ha hδ hδt hl hR r hr z.retained.powers ξ

def retainedGPowerSymbol (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (z : RetainedGPowers) (hq : 0 < z.retained.q) : BoundedSymbol (Point d) where
  symbol ξ := (physicalRealSymbol (physicalRetainedGPower ε a t l r R G z) ξ : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (contDiff_physicalRealSymbol
      (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G z)).continuous.measurable
  bound := ⟨fixedProductLowXBound δ R z.retained.powers,
    fixedProductLowXBound_nonneg hδ hR z.retained.powers⟩
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact physicalRetainedGPower_lowX_bound ε ha hδ hδt hl hR r hr G z hq ξ

def retainedGMarkedSymbol (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G H : ℝ) (z : RetainedGPowers) : BoundedSymbol (Point d) :=
  supportedPolynomialBoundedSymbol
    (contDiff_physicalHighGCutoff H (contDiff_physicalRetainedGPower ε ha ht hl r hr R G z))
    ((physicalRetainedGPower_supported ε ha t l r R G z).highGCutoff H)

theorem retainedGMarkedSymbol_mul (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G H : ℝ) (z w : RetainedGPowers) (hw : 0 < w.retained.q) (ξ : Point d) :
    (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H (z.combine w)).symbol ξ =
      (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).symbol ξ *
        (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G w hw).symbol ξ := by
  change (physicalHighGCutoff ε H (physicalRetainedGPower ε a t l r R G (z.combine w))
    (physicalMomentum ξ) : ℂ) =
      (physicalHighGCutoff ε H (physicalRetainedGPower ε a t l r R G z)
        (physicalMomentum ξ) : ℂ) *
      (physicalRetainedGPower ε a t l r R G w (physicalMomentum ξ) : ℂ)
  simp only [physicalHighGCutoff, ← physicalRetainedGPower_mul, Complex.ofReal_mul]
  ring

theorem retainedGMarkedSymbol_operator_mul (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G H : ℝ) (z w : RetainedGPowers) (hw : 0 < w.retained.q) :
    (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H (z.combine w)).operator volume =
      (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume *
        (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G w hw).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  exact retainedGMarkedSymbol_mul ε ha hδ hδt hl hR r hr G H z w hw

end HighDimensionalNeumannPolya
