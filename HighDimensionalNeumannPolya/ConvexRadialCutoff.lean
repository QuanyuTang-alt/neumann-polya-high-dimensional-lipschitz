module

public import HighDimensionalNeumannPolya.PhysicalRetainedPowers

/-!
The literal convex interpolation of successive radial cutoffs. Its
parameter derivative vanishes below the smaller cutoff and has an
explicit smooth high-factor decomposition.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

def radialRetainedCutoff (R x : ℝ) : ℝ := 1 - Real.smoothTransition (x - R)

def radialCutoffInterpolation (R s x : ℝ) : ℝ :=
  (1 - s) * radialRetainedCutoff R x + s * radialRetainedCutoff (2 * R) x

def radialCutoffIncrement (R x : ℝ) : ℝ :=
  radialRetainedCutoff (2 * R) x - radialRetainedCutoff R x

theorem radialRetainedCutoff_nonneg (R x : ℝ) : 0 ≤ radialRetainedCutoff R x :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem radialRetainedCutoff_le_one (R x : ℝ) : radialRetainedCutoff R x ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem radialRetainedCutoff_mono {R S : ℝ} (hRS : R ≤ S) (x : ℝ) :
    radialRetainedCutoff R x ≤ radialRetainedCutoff S x := by
  exact sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_left hRS x)) 1

theorem radialRetainedCutoff_eq_one {R x : ℝ} (hx : x ≤ R) :
    radialRetainedCutoff R x = 1 := by
  rw [radialRetainedCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx), sub_zero]

theorem radialRetainedCutoff_eq_zero {R x : ℝ} (hx : R + 1 ≤ x) :
    radialRetainedCutoff R x = 0 := by
  rw [radialRetainedCutoff, Real.smoothTransition.one_of_one_le (by linarith only [hx]), sub_self]

theorem radialCutoffInterpolation_nonneg (R : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (x : ℝ) : 0 ≤ radialCutoffInterpolation R s x :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) (radialRetainedCutoff_nonneg R x))
    (mul_nonneg hs (radialRetainedCutoff_nonneg (2 * R) x))

theorem radialCutoffInterpolation_le_one (R : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (x : ℝ) : radialCutoffInterpolation R s x ≤ 1 := by
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (radialRetainedCutoff_le_one R x) (sub_nonneg.mpr hs1))
    (mul_le_mul_of_nonneg_left (radialRetainedCutoff_le_one (2 * R) x) hs)).trans_eq (by ring)

theorem radialCutoffInterpolation_le_large {R s : ℝ} (hR : 0 ≤ R)
    (_hs : 0 ≤ s) (hs1 : s ≤ 1) (x : ℝ) :
    radialCutoffInterpolation R s x ≤ radialRetainedCutoff (2 * R) x := by
  have h := radialRetainedCutoff_mono (by linarith only [hR] : R ≤ 2 * R) x
  exact (add_le_add
    (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs1))
    (le_refl (s * radialRetainedCutoff (2 * R) x))).trans_eq (by ring)

theorem radialCutoffInterpolation_zero (R x : ℝ) :
    radialCutoffInterpolation R 0 x = radialRetainedCutoff R x := by
  simp only [radialCutoffInterpolation, sub_zero, one_mul, zero_mul, add_zero]

theorem radialCutoffInterpolation_one (R x : ℝ) :
    radialCutoffInterpolation R 1 x = radialRetainedCutoff (2 * R) x := by
  simp only [radialCutoffInterpolation, sub_self, zero_mul, one_mul, zero_add]

theorem radialCutoffInterpolation_eq_one {R : ℝ} (hR : 0 ≤ R) (s : ℝ) {x : ℝ}
    (hx : x ≤ R) : radialCutoffInterpolation R s x = 1 := by
  rw [radialCutoffInterpolation, radialRetainedCutoff_eq_one hx,
    radialRetainedCutoff_eq_one (hx.trans (by linarith only [hR]))]
  ring

theorem radialCutoffInterpolation_eq_zero (R s : ℝ) {x : ℝ}
    (hx : 2 * R + 1 ≤ x) (hR : 0 ≤ R) : radialCutoffInterpolation R s x = 0 := by
  rw [radialCutoffInterpolation, radialRetainedCutoff_eq_zero hx,
    radialRetainedCutoff_eq_zero (by linarith only [hx, hR]), mul_zero, mul_zero, add_zero]

theorem radialCutoffIncrement_nonneg {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    0 ≤ radialCutoffIncrement R x :=
  sub_nonneg.mpr (radialRetainedCutoff_mono (by linarith only [hR]) x)

theorem radialCutoffIncrement_le_large (R x : ℝ) :
    radialCutoffIncrement R x ≤ radialRetainedCutoff (2 * R) x :=
  sub_le_self _ (radialRetainedCutoff_nonneg R x)

theorem radialCutoffIncrement_le_one (R x : ℝ) : radialCutoffIncrement R x ≤ 1 :=
  (radialCutoffIncrement_le_large R x).trans (radialRetainedCutoff_le_one (2 * R) x)

theorem radialCutoffIncrement_eq_zero {R : ℝ} (hR : 0 ≤ R) {x : ℝ} (hx : x ≤ R) :
    radialCutoffIncrement R x = 0 := by
  rw [radialCutoffIncrement, radialRetainedCutoff_eq_one hx,
    radialRetainedCutoff_eq_one (hx.trans (by linarith only [hR])), sub_self]

theorem radialCutoffIncrement_high_factor {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    radialCutoffIncrement R x =
      Real.smoothTransition (x - (R - 1)) * radialCutoffIncrement R x := by
  by_cases hx : x ≤ R
  · rw [radialCutoffIncrement_eq_zero hR hx, mul_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith only [lt_of_not_ge hx]), one_mul]

theorem hasDerivAt_radialCutoffInterpolation (R s x : ℝ) :
    HasDerivAt (fun v => radialCutoffInterpolation R v x) (radialCutoffIncrement R x) s := by
  have h := (((hasDerivAt_const s 1).sub (hasDerivAt_id s)).mul_const
    (radialRetainedCutoff R x)).add
      ((hasDerivAt_id s).mul_const (radialRetainedCutoff (2 * R) x))
  change HasDerivAt (fun v => radialCutoffInterpolation R v x) _ s at h
  convert h using 1
  unfold radialCutoffIncrement
  ring

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalConvexLowXMark (ε : ℝ≥0) (t R s : ℝ) (y : Point d) : ℝ :=
  radialCutoffInterpolation R s (physicalXSymbol ε ((d : ℝ) / 2) t y)

def physicalConvexIncrement (ε : ℝ≥0) (t R : ℝ) (y : Point d) : ℝ :=
  radialCutoffIncrement R (physicalXSymbol ε ((d : ℝ) / 2) t y)

theorem contDiff_physicalConvexLowXMark (ε : ℝ≥0) (t R s : ℝ) :
    ContDiff ℝ 1 (physicalConvexLowXMark (d := d) ε t R s) := by
  unfold physicalConvexLowXMark radialCutoffInterpolation radialRetainedCutoff
  exact ((contDiff_const.sub
    (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) R)).const_smul (1 - s)).add
      ((contDiff_const.sub
        (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) (2 * R))).const_smul s)

theorem contDiff_physicalConvexIncrement (ε : ℝ≥0) (t R : ℝ) :
    ContDiff ℝ 1 (physicalConvexIncrement (d := d) ε t R) := by
  unfold physicalConvexIncrement radialCutoffIncrement radialRetainedCutoff
  exact (contDiff_const.sub
    (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) (2 * R))).sub
      (contDiff_const.sub (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) R))

theorem PhysicalPolynomialControl.convex {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f g : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : PhysicalPolynomialControl ε t N C f) (hd : PhysicalPolynomialControl ε t N C g)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    PhysicalPolynomialControl ε t N C (fun y => (1 - s) * f y + s * g y) := by
  intro e he ξ hx
  have hf' := (hf.differentiable (by norm_num) (physicalMomentum ξ)).hasFDerivAt
  have hg' := (hg.differentiable (by norm_num) (physicalMomentum ξ)).hasFDerivAt
  have hder := (hf'.const_mul (1 - s)).add (hg'.const_mul s)
  change HasFDerivAt (fun y => (1 - s) * f y + s * g y) _ (physicalMomentum ξ) at hder
  have hbound {u v : ℝ} (hu : |u| ≤ C * endpointPolynomialBase ε e ξ ^ N)
      (hv : |v| ≤ C * endpointPolynomialBase ε e ξ ^ N) :
      |(1 - s) * u + s * v| ≤ C * endpointPolynomialBase ε e ξ ^ N := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hs1))
      (mul_le_mul_of_nonneg_left hv hs)).trans_eq (by ring)
  refine ⟨hbound (hc e he ξ hx).1 (hd e he ξ hx).1, ?_⟩
  rw [hder.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  exact hbound (hc e he ξ hx).2 (hd e he ξ hx).2

theorem PhysicalPolynomialControl.sub {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f g : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : PhysicalPolynomialControl ε t N C f) (hd : PhysicalPolynomialControl ε t N C g) :
    PhysicalPolynomialControl ε t N (2 * C) (fun y => f y - g y) := by
  intro e he ξ hx
  have hder := ((hf.differentiable (by norm_num) (physicalMomentum ξ)).hasFDerivAt).sub
    (hg.differentiable (by norm_num) (physicalMomentum ξ)).hasFDerivAt
  change HasFDerivAt (fun y => f y - g y) _ (physicalMomentum ξ) at hder
  have hbound {u v : ℝ} (hu : |u| ≤ C * endpointPolynomialBase ε e ξ ^ N)
      (hv : |v| ≤ C * endpointPolynomialBase ε e ξ ^ N) :
      |u - v| ≤ 2 * C * endpointPolynomialBase ε e ξ ^ N := by
    have h : |u - v| ≤ |u| + |v| := by simpa only [Real.norm_eq_abs] using norm_sub_le u v
    exact h.trans ((add_le_add hu hv).trans_eq (by ring))
  constructor
  · exact hbound (hc e he ξ hx).1 (hd e he ξ hx).1
  · rw [hder.fderiv]
    simp only [sub_apply]
    exact hbound (hc e he ξ hx).2 (hd e he ξ hx).2

theorem physicalConvexLowXMark_control (ε : ℝ≥0) {t T s : ℝ} (hT : 0 ≤ T)
    (htT : t ≤ T) (R : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    PhysicalPolynomialControl (d := d) ε t 1 (highXMarkConstant ε T)
      (physicalConvexLowXMark ε t R s) := by
  exact (physicalPolynomialControl_lowXMark ε hT htT R).convex
    (contDiff_const.sub (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) R))
    (contDiff_const.sub (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) (2 * R)))
    (physicalPolynomialControl_lowXMark ε hT htT (2 * R)) hs hs1

theorem physicalConvexIncrement_control (ε : ℝ≥0) {t T : ℝ} (hT : 0 ≤ T)
    (htT : t ≤ T) (R : ℝ) :
    PhysicalPolynomialControl (d := d) ε t 1 (2 * highXMarkConstant ε T)
      (physicalConvexIncrement ε t R) := by
  exact (physicalPolynomialControl_lowXMark ε hT htT (2 * R)).sub
    (contDiff_const.sub (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) (2 * R)))
    (contDiff_const.sub (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) R))
    (physicalPolynomialControl_lowXMark ε hT htT R)

end HighDimensionalNeumannPolya
