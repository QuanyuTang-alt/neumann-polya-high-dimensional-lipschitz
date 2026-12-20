module

public import HighDimensionalNeumannPolya.ConvexRadialCutoff

/-!
Products with powers of the interpolated cutoff and of its parameter
increment. These keep all factors of the actual interpolation derivative.
Polynomial controls are independent of the cutoff and the interpolation
parameter. Every product retaining at least one cutoff or increment has
an explicit dimension-independent bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalConvexLowXPower (ε : ℝ≥0) (t R s : ℝ) (q : ℕ)
    (f : Point d → ℝ) (y : Point d) : ℝ :=
  f y * physicalConvexLowXMark ε t R s y ^ q

def physicalConvexIncrementPower (ε : ℝ≥0) (t R : ℝ) (p : ℕ)
    (f : Point d → ℝ) (y : Point d) : ℝ :=
  f y * physicalConvexIncrement ε t R y ^ p

theorem contDiff_physicalConvexLowXPower {ε : ℝ≥0} (t R s : ℝ) (q : ℕ)
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (physicalConvexLowXPower ε t R s q f) :=
  hf.mul ((contDiff_physicalConvexLowXMark ε t R s).pow q)

theorem contDiff_physicalConvexIncrementPower {ε : ℝ≥0} (t R : ℝ) (p : ℕ)
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (physicalConvexIncrementPower ε t R p f) :=
  hf.mul ((contDiff_physicalConvexIncrement ε t R).pow p)

theorem PhysicalPolynomialControl.convexLowXPower {ε : ℝ≥0} {t T C s : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C)
    (hc : PhysicalPolynomialControl ε t N C f) (hT : 0 ≤ T) (htT : t ≤ T)
    (R : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (q : ℕ) :
    PhysicalPolynomialControl ε t (N + q) (C * (2 * highXMarkConstant ε T) ^ q)
      (physicalConvexLowXPower ε t R s q f) := by
  induction q with
  | zero =>
    change PhysicalPolynomialControl ε t (N + 0) (C * (2 * highXMarkConstant ε T) ^ 0)
      (fun y => f y * physicalConvexLowXMark ε t R s y ^ 0)
    simpa only [pow_zero, mul_one, Nat.add_zero] using hc
  | succ q ih =>
    have hCq : 0 ≤ C * (2 * highXMarkConstant ε T) ^ q := by
      exact mul_nonneg hC (pow_nonneg (mul_nonneg (by norm_num)
        (highXMarkConstant_nonneg ε hT)) q)
    have h := ih.mul (contDiff_physicalConvexLowXPower t R s q hf)
      (contDiff_physicalConvexLowXMark ε t R s) hCq (highXMarkConstant_nonneg ε hT)
      (physicalConvexLowXMark_control ε hT htT R hs hs1)
    have heq : physicalConvexLowXPower ε t R s (q + 1) f =
        fun y => physicalConvexLowXPower ε t R s q f y * physicalConvexLowXMark ε t R s y := by
      funext y
      simp only [physicalConvexLowXPower, pow_succ, mul_assoc]
    have hcoeff : C * (2 * highXMarkConstant ε T) ^ (q + 1) =
        2 * (C * (2 * highXMarkConstant ε T) ^ q) * highXMarkConstant ε T := by
      rw [pow_succ]; ring
    rw [heq, hcoeff]
    simpa only [Nat.add_assoc] using h

theorem PhysicalPolynomialControl.convexIncrementPower {ε : ℝ≥0} {t T C : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C)
    (hc : PhysicalPolynomialControl ε t N C f) (hT : 0 ≤ T) (htT : t ≤ T)
    (R : ℝ) (p : ℕ) :
    PhysicalPolynomialControl ε t (N + p) (C * (4 * highXMarkConstant ε T) ^ p)
      (physicalConvexIncrementPower ε t R p f) := by
  induction p with
  | zero =>
    change PhysicalPolynomialControl ε t (N + 0) (C * (4 * highXMarkConstant ε T) ^ 0)
      (fun y => f y * physicalConvexIncrement ε t R y ^ 0)
    simpa only [pow_zero, mul_one, Nat.add_zero] using hc
  | succ p ih =>
    have hCp : 0 ≤ C * (4 * highXMarkConstant ε T) ^ p := by
      exact mul_nonneg hC (pow_nonneg (mul_nonneg (by norm_num)
        (highXMarkConstant_nonneg ε hT)) p)
    have h := ih.mul (contDiff_physicalConvexIncrementPower t R p hf)
      (contDiff_physicalConvexIncrement ε t R) hCp
      (mul_nonneg (by norm_num) (highXMarkConstant_nonneg ε hT))
      (physicalConvexIncrement_control ε hT htT R)
    have heq : physicalConvexIncrementPower ε t R (p + 1) f =
        fun y => physicalConvexIncrementPower ε t R p f y * physicalConvexIncrement ε t R y := by
      funext y
      simp only [physicalConvexIncrementPower, pow_succ, mul_assoc]
    have hcoeff : C * (4 * highXMarkConstant ε T) ^ (p + 1) =
        2 * (C * (4 * highXMarkConstant ε T) ^ p) * (2 * highXMarkConstant ε T) := by
      rw [pow_succ]; ring
    rw [heq, hcoeff]
    simpa only [Nat.add_assoc] using h

structure ConvexRetainedPowers where
  powers : FixedProductPowers
  q : ℕ
  p : ℕ

def ConvexRetainedPowers.advance (z : ConvexRetainedPowers) (u : FixedProductPowers) :
    ConvexRetainedPowers := ⟨z.powers.combine u, z.q + 1, z.p⟩

def physicalConvexRetainedProduct (ε : ℝ≥0) (a t l : ℝ) (r : Point d)
    (R s : ℝ) (z : ConvexRetainedPowers) : Point d → ℝ :=
  physicalConvexIncrementPower ε t R z.p
    (physicalConvexLowXPower ε t R s z.q
      (physicalFixedProduct ε a t l r z.powers.m z.powers.n z.powers.j))

def convexRetainedEnvelopeConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : ConvexRetainedPowers) : ℝ :=
  fixedProductEnvelopeConstant ε a ha δ T z.powers.m z.powers.n z.powers.j *
    (2 * highXMarkConstant ε T) ^ z.q * (4 * highXMarkConstant ε T) ^ z.p

theorem convexRetainedEnvelopeConstant_nonneg (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (z : ConvexRetainedPowers) :
    0 ≤ convexRetainedEnvelopeConstant ε a ha δ T z := by
  unfold convexRetainedEnvelopeConstant
  exact mul_nonneg (mul_nonneg (fixedProductEnvelopeConstant_nonneg ε ha hδ hT _ _ _)
    (pow_nonneg (mul_nonneg (by norm_num) (highXMarkConstant_nonneg ε hT)) _))
    (pow_nonneg (mul_nonneg (by norm_num) (highXMarkConstant_nonneg ε hT)) _)

theorem contDiff_physicalConvexRetainedProduct (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R s : ℝ) (z : ConvexRetainedPowers) :
    ContDiff ℝ 1 (physicalConvexRetainedProduct ε a t l r R s z) :=
  contDiff_physicalConvexIncrementPower t R z.p
    (contDiff_physicalConvexLowXPower t R s z.q (contDiff_physicalFixedProduct ε ha ht hl r hr _ _ _))

theorem physicalConvexRetainedProduct_supported (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (t l : ℝ) (r : Point d) (R s : ℝ) (z : ConvexRetainedPowers) :
    PhysicalSupported ε t (physicalConvexRetainedProduct ε a t l r R s z) :=
  ((physicalFixedProduct_supported ε ha t l r _ _ _).mul_right
    (fun y => physicalConvexLowXMark ε t R s y ^ z.q)).mul_right
      (fun y => physicalConvexIncrement ε t R y ^ z.p)

theorem physicalConvexRetainedProduct_control (hd : 4 ≤ d) (ε : ℝ≥0) {a δ t l T s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : ConvexRetainedPowers) :
    PhysicalPolynomialControl ε t (z.powers.m + (z.powers.n + 1) + z.q + z.p)
      (convexRetainedEnvelopeConstant ε a ha δ T z)
      (physicalConvexRetainedProduct ε a t l r R s z) := by
  have hT : 0 ≤ T := ((hδ.le.trans hδt).trans htT)
  have hc := (physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr
    z.powers.m z.powers.n z.powers.j).convexLowXPower
    (contDiff_physicalFixedProduct ε ha (hδ.trans_le hδt) hl r hr
      z.powers.m z.powers.n z.powers.j)
    (fixedProductEnvelopeConstant_nonneg ε ha hδ hT z.powers.m z.powers.n z.powers.j)
    hT htT R hs hs1 z.q
  exact hc.convexIncrementPower
    (contDiff_physicalConvexLowXPower t R s z.q
      (contDiff_physicalFixedProduct ε ha (hδ.trans_le hδt) hl r hr _ _ _))
    (mul_nonneg (fixedProductEnvelopeConstant_nonneg ε ha hδ hT _ _ _)
      (pow_nonneg (mul_nonneg (by norm_num) (highXMarkConstant_nonneg ε hT)) _))
    hT htT R z.p

theorem nonnegative_cutoff_powers_le {u v w : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (huw : u ≤ w) (hvw : v ≤ w)
    (q p : ℕ) (hqp : 0 < q + p) : u ^ q * v ^ p ≤ w := by
  cases q with
  | zero =>
    cases p with
    | zero => omega
    | succ p =>
      simp only [pow_zero, one_mul, pow_succ]
      exact ((mul_le_mul_of_nonneg_right (pow_le_one₀ hv hv1) hv).trans_eq (one_mul v)).trans hvw
  | succ q =>
    rw [pow_succ, mul_assoc, mul_comm u (v ^ p), ← mul_assoc]
    have hp : u ^ q * v ^ p ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hu hu1) (pow_le_one₀ hv hv1) (pow_nonneg hv p)
        (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul 1)
    exact ((mul_le_mul_of_nonneg_right hp hu).trans_eq (one_mul u)).trans huw

theorem physicalConvexRetainedProduct_bound (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : ConvexRetainedPowers) (hqp : 0 < z.q + z.p) (ξ : Point d) :
    |physicalRealSymbol (physicalConvexRetainedProduct ε a t l r R s z) ξ| ≤
      fixedProductLowXBound δ (2 * R) z.powers := by
  let x := physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ)
  have hpow := nonnegative_cutoff_powers_le (radialCutoffInterpolation_nonneg R hs hs1 x)
    (radialCutoffInterpolation_le_one R hs hs1 x) (radialCutoffIncrement_nonneg hR x)
    (radialCutoffIncrement_le_one R x) (radialCutoffInterpolation_le_large hR hs hs1 x)
    (radialCutoffIncrement_le_large R x) z.q z.p hqp
  have hprod := physicalFixedProduct_lowX_bound ε ha hδ hδt hl (by positivity : 0 ≤ 2 * R)
    r hr z.powers ξ
  change |(physicalFixedProduct ε a t l r _ _ _ (physicalMomentum ξ) *
    radialCutoffInterpolation R s x ^ z.q) * radialCutoffIncrement R x ^ z.p| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (radialCutoffInterpolation_nonneg R hs hs1 x) _),
    abs_of_nonneg (pow_nonneg (radialCutoffIncrement_nonneg hR x) _), mul_assoc]
  apply (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans
  change |physicalFixedProduct ε a t l r z.powers.m z.powers.n z.powers.j (physicalMomentum ξ) *
    radialRetainedCutoff (2 * R) x| ≤ _ at hprod
  rw [abs_mul, abs_of_nonneg (radialRetainedCutoff_nonneg (2 * R) x)] at hprod
  exact hprod

def convexRetainedSymbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ t l R s : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : ConvexRetainedPowers) (hqp : 0 < z.q + z.p) : BoundedSymbol (Point d) where
  symbol ξ := (physicalRealSymbol (physicalConvexRetainedProduct ε a t l r R s z) ξ : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (contDiff_physicalRealSymbol
      (contDiff_physicalConvexRetainedProduct ε ha (hδ.trans_le hδt) hl r hr R s z)).continuous.measurable
  bound := ⟨fixedProductLowXBound δ (2 * R) z.powers,
    fixedProductLowXBound_nonneg hδ (by positivity) z.powers⟩
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact physicalConvexRetainedProduct_bound ε ha hδ hδt hl hR hs hs1 r hr z hqp ξ

theorem convexRetainedSymbol_norm_le (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : ConvexRetainedPowers) (hqp : 0 < z.q + z.p) :
    ‖(convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr z hqp).operator volume‖ ≤
      fixedProductLowXBound δ (2 * R) z.powers :=
  (convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr z hqp).norm_operator_le volume

theorem convexRetainedSymbol_supported (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : ConvexRetainedPowers) (hqp : 0 < z.q + z.p) (ξ : Point d)
    (hξ : (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖) :
    (convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr z hqp).symbol ξ = 0 :=
  supportedPolynomialBoundedSymbol_supported
    (contDiff_physicalConvexRetainedProduct ε ha (hδ.trans_le hδt) hl r hr R s z)
    (physicalConvexRetainedProduct_supported ε ha t l r R s z) ξ hξ

theorem physicalConvexRetainedProduct_increment_supported (ε : ℝ≥0)
    (a t l : ℝ) (r : Point d) {R : ℝ} (hR : 0 ≤ R) (s : ℝ)
    (z : ConvexRetainedPowers) (hp : 0 < z.p) (y : Point d)
    (hy : physicalXSymbol ε ((d : ℝ) / 2) t y ≤ R) :
    physicalConvexRetainedProduct ε a t l r R s z y = 0 := by
  change _ * radialCutoffIncrement R _ ^ z.p = 0
  rw [radialCutoffIncrement_eq_zero hR hy, zero_pow (by omega : z.p ≠ 0), mul_zero]

theorem physicalConvexRetainedProduct_increment_high_factor (ε : ℝ≥0)
    (a t l : ℝ) (r : Point d) {R : ℝ} (hR : 0 ≤ R) (s : ℝ)
    (z : ConvexRetainedPowers) (hp : 0 < z.p) :
    physicalConvexRetainedProduct ε a t l r R s z =
      physicalHighXCutoff ε t (2 * (R - 1)) (physicalConvexRetainedProduct ε a t l r R s z) := by
  funext y
  by_cases hy : physicalXSymbol ε ((d : ℝ) / 2) t y ≤ R
  · rw [physicalHighXCutoff, physicalConvexRetainedProduct_increment_supported ε a t l r hR s z hp y hy,
      zero_mul]
  · have hmark : physicalHighMark (physicalXSymbol ε ((d : ℝ) / 2) t) (2 * (R - 1) / 2) y = 1 := by
      exact Real.smoothTransition.one_of_one_le (by linarith only [lt_of_not_ge hy])
    rw [physicalHighXCutoff, hmark, mul_one]

theorem hasDerivAt_physicalConvexRetainedProduct (ε : ℝ≥0) (a t l : ℝ) (r : Point d)
    (R s : ℝ) (w : FixedProductPowers) (q p : ℕ) (y : Point d) :
    HasDerivAt (fun v => physicalConvexRetainedProduct ε a t l r R v ⟨w, q + 1, p⟩ y)
      ((q + 1 : ℝ) * physicalConvexRetainedProduct ε a t l r R s ⟨w, q, p + 1⟩ y) s := by
  have h := (((hasDerivAt_radialCutoffInterpolation R s
    (physicalXSymbol ε ((d : ℝ) / 2) t y)).pow (q + 1)).const_mul
      (physicalFixedProduct ε a t l r w.m w.n w.j y)).mul_const
        (physicalConvexIncrement ε t R y ^ p)
  change HasDerivAt
    (fun v => physicalConvexRetainedProduct ε a t l r R v ⟨w, q + 1, p⟩ y) _ s at h
  convert h using 1
  simp only [physicalConvexRetainedProduct, physicalConvexIncrementPower, physicalConvexLowXPower,
    physicalConvexLowXMark, physicalConvexIncrement, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
    pow_succ]
  ring

end HighDimensionalNeumannPolya
