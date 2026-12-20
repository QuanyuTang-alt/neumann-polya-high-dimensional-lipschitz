module

public import HighDimensionalNeumannPolya.SourceAngularMoments
public import HighDimensionalNeumannPolya.SmoothLayerPartition
public import HighDimensionalNeumannPolya.OriginalAnalyticWeight
public import HighDimensionalNeumannPolya.SquareRootEdge
public import HighDimensionalNeumannPolya.PhysicalTailCutoffs

/-!
Value and physical directional derivative bounds for the manuscript's
literal X, g, k, h, F-1 and smooth X+g layers. The constants do not
depend on the dimension, the layer index, or the maximum of g.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem sourcePolynomialControl_one (ε : ℝ≥0) (t : ℝ) :
    SourcePolynomialControl (d := d) ε t 0 1 (fun _ => (1 : ℝ)) := by
  intro e _ ξ _
  constructor
  · simp
  · rw [show (fun _ : Point d => (1 : ℝ)) = Function.const (Point d) 1 from rfl,
      fderiv_const]
    simp

theorem SourcePolynomialControl.mul {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ}
    {f g : Point d → ℝ} (hfc : SourcePolynomialControl ε t N C f)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hgc : SourcePolynomialControl ε t M D g) :
    SourcePolynomialControl ε t (N + M) (2 * C * D) (fun y => f y * g y) := by
  intro e he ξ hx
  obtain ⟨hfv, hfd⟩ := hfc e he ξ hx
  obtain ⟨hgv, hgd⟩ := hgc e he ξ hx
  let B := sourcePolynomialBase ε t e ξ
  have hB : 0 ≤ B := sourcePolynomialBase_nonneg ε t e ξ
  have hval := mul_le_mul hfv hgv (abs_nonneg _) (mul_nonneg hC (pow_nonneg hB N))
  have h₁ := mul_le_mul hfd hgv (abs_nonneg _) (mul_nonneg hC (pow_nonneg hB N))
  have h₂ := mul_le_mul hfv hgd (abs_nonneg _) (mul_nonneg hC (pow_nonneg hB N))
  have hnon : 0 ≤ C * D * B ^ (N + M) := by positivity
  have heq : C * B ^ N * (D * B ^ M) = C * D * B ^ (N + M) := by
    rw [pow_add]
    ring
  change |f (physicalMomentum ξ) * g (physicalMomentum ξ)| ≤ _ ∧ _
  constructor
  · rw [abs_mul]
    exact (hval.trans_eq heq).trans (by
      change _ ≤ 2 * C * D * B ^ (N + M)
      nlinarith only [hnon])
  · have hder := (hf.differentiable (by norm_num) (physicalMomentum ξ)).hasFDerivAt.mul
      (hg.differentiable (by norm_num) (physicalMomentum ξ)).hasFDerivAt
    change HasFDerivAt (fun y => f y * g y) _ (physicalMomentum ξ) at hder
    rw [hder.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      calc
        _ ≤ C * B ^ N * (D * B ^ M) + C * B ^ N * (D * B ^ M) := by
          simpa only [mul_comm] using add_le_add h₂ h₁
        _ = 2 * C * D * sourcePolynomialBase ε t e ξ ^ (N + M) := by
          change _ = 2 * C * D * B ^ (N + M)
          rw [pow_add]
          ring)

theorem sourcePolynomialControl_X (ε : ℝ≥0) (t : ℝ) :
    SourcePolynomialControl (d := d) ε t 1 (1 + (40 * ε + 2))
      (physicalXSymbol ε ((d : ℝ) / 2) t) := by
  intro e he ξ hx
  have hB := sourcePolynomialBase_one_le ε t e ξ
  have hB0 := sourcePolynomialBase_nonneg ε t e ξ
  have hz : |⟪physicalMomentum ξ, e⟫_ℝ| ≤ sourcePolynomialBase ε t e ξ := by
    unfold sourcePolynomialBase
    linarith only [le_max_right (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0,
      regularization_nonneg ε ξ]
  have hX : |frozenXSymbol ε ((d : ℝ) / 2) t ξ| ≤ sourcePolynomialBase ε t e ξ := by
    apply abs_le.mpr
    constructor
    · linarith only [hx, hB]
    · unfold sourcePolynomialBase
      linarith only [le_max_left (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0,
        regularization_nonneg ε ξ, abs_nonneg ⟪physicalMomentum ξ, e⟫_ℝ]
  have hε := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 40 * (ε : ℝ))
  simp only [pow_one]
  constructor
  · rw [physicalXSymbol_physicalMomentum]
    exact hX.trans (by
      nlinarith only [mul_nonneg (by positivity : 0 ≤ 40 * (ε : ℝ) + 2) hB0])
  · exact (physicalXSymbol_direction_le ε _ t _ e he).trans (by
      nlinarith only [hε, hz, hB0])

theorem sourcePolynomialControl_regularization (ε : ℝ≥0) (t : ℝ) :
    SourcePolynomialControl (d := d) ε t 1 (1 + 40 * ε) (physicalRegularization ε) := by
  intro e he ξ _
  have hB := sourcePolynomialBase_one_le ε t e ξ
  have hB0 := sourcePolynomialBase_nonneg ε t e ξ
  have hg : regularization ε ξ ≤ sourcePolynomialBase ε t e ξ := by
    unfold sourcePolynomialBase
    linarith only [le_max_right (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0,
      abs_nonneg ⟪physicalMomentum ξ, e⟫_ℝ]
  simp only [pow_one]
  constructor
  · rw [physicalRegularization_physicalMomentum, abs_of_nonneg (regularization_nonneg ε ξ)]
    exact hg.trans (by nlinarith only [mul_nonneg (by positivity : 0 ≤ 40 * (ε : ℝ)) hB0])
  · exact (physicalRegularization_direction_le ε _ e he).trans (by
      have h := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 40 * (ε : ℝ))
      nlinarith only [h, hB0])

theorem physicalLayerCoordinate_direction_le (ε : ℝ≥0) (t : ℝ)
    (y e : Point d) (he : ‖e‖ = 1) :
    |fderiv ℝ (physicalLayerCoordinate ε t) y e| ≤ 80 * ε + 2 * |⟪y, e⟫_ℝ| := by
  have h := ((contDiff_physicalXSymbol ε ((d : ℝ) / 2) t (n := ⊤)).differentiable
    (by norm_num) y).hasFDerivAt.add
      ((contDiff_physicalRegularization ε (n := ⊤)).differentiable (by norm_num) y).hasFDerivAt
  change HasFDerivAt (physicalLayerCoordinate ε t) _ y at h
  rw [h.fderiv, add_apply]
  exact (abs_add_le _ _).trans ((add_le_add
    (physicalXSymbol_direction_le ε _ t y e he)
    (physicalRegularization_direction_le ε y e he)).trans_eq (by ring))

def physicalSmoothLayer (ε : ℝ≥0) (t : ℝ) (n : ℕ) (y : Point d) : ℝ :=
  smoothLayer n (physicalLayerCoordinate ε t y)

theorem contDiff_physicalSmoothLayer (ε : ℝ≥0) (t : ℝ) (n : ℕ) {k : ℕ∞} :
    ContDiff ℝ k (physicalSmoothLayer (d := d) ε t n) :=
  (smoothLayer_contDiff n).comp (contDiff_physicalLayerCoordinate ε t)

def sourceLayerConstant (ε : ℝ≥0) : ℝ :=
  1 + 2 * FrozenTrial.transitionDerivativeBound * (80 * ε + 2)

theorem sourceLayerConstant_nonneg (ε : ℝ≥0) : 0 ≤ sourceLayerConstant ε := by
  unfold sourceLayerConstant
  have hK := FrozenTrial.transitionDerivativeBound_pos.le
  positivity

theorem sourcePolynomialControl_smoothLayer (ε : ℝ≥0) (t : ℝ) (n : ℕ) :
    SourcePolynomialControl (d := d) ε t 1 (sourceLayerConstant ε)
      (physicalSmoothLayer ε t n) := by
  intro e he ξ _
  have hB := sourcePolynomialBase_one_le ε t e ξ
  have hB0 := sourcePolynomialBase_nonneg ε t e ξ
  have hz : |⟪physicalMomentum ξ, e⟫_ℝ| ≤ sourcePolynomialBase ε t e ξ := by
    unfold sourcePolynomialBase
    linarith only [le_max_right (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0,
      regularization_nonneg ε ξ]
  have hε := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 80 * (ε : ℝ))
  have hcoef : 80 * ε + 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ≤
      (80 * ε + 2) * sourcePolynomialBase ε t e ξ := by
    nlinarith only [hε, hz]
  have hK : 0 ≤ 2 * FrozenTrial.transitionDerivativeBound :=
    mul_nonneg (by norm_num) FrozenTrial.transitionDerivativeBound_pos.le
  simp only [pow_one]
  constructor
  · exact (smoothLayer_abs_le_one n _).trans (hB.trans (by
      unfold sourceLayerConstant
      nlinarith only [mul_nonneg (mul_nonneg hK (by positivity : 0 ≤ 80 * (ε : ℝ) + 2)) hB0]))
  · have hd := ((contDiff_physicalLayerCoordinate ε t (n := ⊤)).differentiable
      (by norm_num) (physicalMomentum ξ)).hasFDerivAt
    have hm := ((smoothLayer_contDiff n (k := ⊤)).differentiable
      (by norm_num) (physicalLayerCoordinate ε t (physicalMomentum ξ))).hasDerivAt.comp_hasFDerivAt
        (physicalMomentum ξ) hd
    change HasFDerivAt (physicalSmoothLayer ε t n) _ (physicalMomentum ξ) at hm
    rw [hm.fderiv, smul_apply, smul_eq_mul, abs_mul]
    exact ((mul_le_mul (smoothLayer_deriv_le n _)
      (physicalLayerCoordinate_direction_le ε t _ e he) (abs_nonneg _) hK).trans
        (mul_le_mul_of_nonneg_left hcoef hK)).trans (by
          unfold sourceLayerConstant
          nlinarith only [hB0])

def physicalSourceWeightPart (ε : ℝ≥0) (t : ℝ) (y : Point d) : ℝ :=
  Real.smoothTransition (physicalXSymbol ε ((d : ℝ) / 2) t y + 1) *
    physicalRegularization ε y

theorem physicalSourceWeightPart_literal (ε : ℝ≥0) (t : ℝ) (ξ : Point d) :
    physicalSourceWeightPart ε t (physicalMomentum ξ) =
      originalAnalyticWeight ε ((d : ℝ) / 2) t ξ - 1 := by
  rw [physicalSourceWeightPart, physicalXSymbol_physicalMomentum,
    physicalRegularization_physicalMomentum, originalAnalyticWeight]
  ring

theorem contDiff_physicalSourceWeightPart (ε : ℝ≥0) (t : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (physicalSourceWeightPart (d := d) ε t) :=
  ((Real.smoothTransition.contDiff).comp
    ((contDiff_physicalXSymbol ε _ t).add contDiff_const)).mul
      (contDiff_physicalRegularization ε)

theorem physicalSourceWeightPart_supported (ε : ℝ≥0) (t : ℝ) :
    PhysicalSourceSupported (d := d) ε t (physicalSourceWeightPart ε t) := by
  intro y hy
  change Real.smoothTransition (physicalXSymbol ε ((d : ℝ) / 2) t y + 1) * _ = 0
  rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hy]), zero_mul]

theorem SourcePolynomialControl.highMark {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hc : SourcePolynomialControl ε t N C f)
    (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C) (H : ℝ) :
    SourcePolynomialControl ε t N (1 + FrozenTrial.transitionDerivativeBound * C)
      (physicalHighMark f H) := by
  intro e he ξ hx
  have hB : 1 ≤ sourcePolynomialBase ε t e ξ ^ N :=
    one_le_pow₀ (sourcePolynomialBase_one_le ε t e ξ)
  have hB0 := pow_nonneg (sourcePolynomialBase_nonneg ε t e ξ) N
  have hK := FrozenTrial.transitionDerivativeBound_pos.le
  constructor
  · change |Real.smoothTransition (f (physicalMomentum ξ) - H)| ≤ _
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans (hB.trans (by
      nlinarith only [mul_nonneg (mul_nonneg hK hC) hB0]))
  · have hd := (hf.differentiable (by norm_num) (physicalMomentum ξ)).hasFDerivAt.sub_const H
    have hm := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by norm_num)
      (f (physicalMomentum ξ) - H)).hasDerivAt.comp_hasFDerivAt (physicalMomentum ξ) hd
    change HasFDerivAt (physicalHighMark f H) _ (physicalMomentum ξ) at hm
    rw [hm.fderiv, smul_apply, smul_eq_mul, abs_mul]
    have h := mul_le_mul
      (show |deriv Real.smoothTransition (f (physicalMomentum ξ) - H)| ≤
        FrozenTrial.transitionDerivativeBound from
          (by simpa only [Real.norm_eq_abs] using FrozenTrial.norm_deriv_smoothTransition_le _))
      (hc e he ξ hx).2 (abs_nonneg _) hK
    exact h.trans (by nlinarith only [hB0])

def sourceWeightPartConstant (ε : ℝ≥0) : ℝ :=
  2 * (1 + FrozenTrial.transitionDerivativeBound * (1 + (40 * ε + 2))) * (1 + 40 * ε)

theorem sourcePolynomialControl_weightPart (ε : ℝ≥0) (t : ℝ) :
    SourcePolynomialControl (d := d) ε t 2 (sourceWeightPartConstant ε)
      (physicalSourceWeightPart ε t) := by
  have hX : 0 ≤ 1 + (40 * (ε : ℝ) + 2) := by positivity
  have hG : 0 ≤ 1 + 40 * (ε : ℝ) := by positivity
  have hc := (sourcePolynomialControl_X (d := d) ε t).highMark
    (contDiff_physicalXSymbol ε _ t) hX (-1)
  have h := hc.mul
    (contDiff_physicalHighMark (contDiff_physicalXSymbol ε _ t) (-1))
    (contDiff_physicalRegularization ε)
    (add_nonneg zero_le_one (mul_nonneg FrozenTrial.transitionDerivativeBound_pos.le hX))
    hG (sourcePolynomialControl_regularization ε t)
  change SourcePolynomialControl ε t (1 + 1) (sourceWeightPartConstant ε)
    (fun y => Real.smoothTransition (physicalXSymbol ε ((d : ℝ) / 2) t y + 1) *
      physicalRegularization ε y)
  simpa only [physicalHighMark, sub_neg_eq_add, sourceWeightPartConstant] using h

def sourcePhysicalRootConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) : ℝ :=
  1 + (FrozenTrial.rootDerivativeBound a ha : ℝ) * (40 * ε + 2)

theorem sourcePhysicalRootConstant_nonneg (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    0 ≤ sourcePhysicalRootConstant ε a ha := by
  unfold sourcePhysicalRootConstant
  positivity

theorem sourcePolynomialControl_root (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    SourcePolynomialControl (d := d) ε t 1 (sourcePhysicalRootConstant ε a ha)
      (physicalRootSymbol ε a t) := by
  intro e he ξ _
  let X := frozenXSymbol ε ((d : ℝ) / 2) t ξ
  let B := sourcePolynomialBase ε t e ξ
  have hB : 1 ≤ B := sourcePolynomialBase_one_le ε t e ξ
  have hB0 : 0 ≤ B := sourcePolynomialBase_nonneg ε t e ξ
  have hXB : max X 0 ≤ B := by
    dsimp only [B, sourcePolynomialBase]
    linarith only [regularization_nonneg ε ξ, abs_nonneg ⟪physicalMomentum ξ, e⟫_ℝ]
  have hBB : B ≤ B ^ 2 := by nlinarith only [hB, hB0]
  have hroot : |frozenRootSymbol ε a t ξ| ≤ B := by
    change |FrozenTrial.cutoffRoot a X| ≤ B
    rw [abs_of_nonneg (FrozenTrial.cutoffRoot_nonneg a X)]
    apply (sq_le_sq₀ (FrozenTrial.cutoffRoot_nonneg a X) hB0).mp
    exact (FrozenTrial.cutoffH_le_positive a X).trans (hXB.trans hBB)
  have hz : |⟪physicalMomentum ξ, e⟫_ℝ| ≤ B := by
    dsimp only [B, sourcePolynomialBase]
    linarith only [le_max_right X 0, regularization_nonneg ε ξ]
  have hε := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 40 * (ε : ℝ))
  have hcoef : 40 * ε + 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ≤ (40 * ε + 2) * B := by
    nlinarith only [hε, hz]
  simp only [pow_one]
  constructor
  · rw [physicalRootSymbol_physicalMomentum]
    exact hroot.trans (by
      unfold sourcePhysicalRootConstant
      change B ≤ (1 + _) * B
      nlinarith only [mul_nonneg (mul_nonneg (FrozenTrial.rootDerivativeBound a ha).coe_nonneg
        (by positivity : 0 ≤ 40 * (ε : ℝ) + 2)) hB0])
  · exact ((physicalCutoffRoot_direction_le ε ((d : ℝ) / 2) t ha
      (physicalMomentum ξ) e he).trans
        (mul_le_mul_of_nonneg_left hcoef (FrozenTrial.rootDerivativeBound a ha).coe_nonneg)).trans
          (by unfold sourcePhysicalRootConstant; change _ ≤ (1 + _) * B; nlinarith only [hB0])

def physicalSourceH (ε : ℝ≥0) (a t : ℝ) (y : Point d) : ℝ :=
  physicalRootSymbol ε a t y * physicalRootSymbol ε a t y

theorem physicalSourceH_literal (ε : ℝ≥0) (a t : ℝ) (ξ : Point d) :
    physicalSourceH ε a t (physicalMomentum ξ) =
      FrozenTrial.cutoffH a (frozenXSymbol ε ((d : ℝ) / 2) t ξ) := by
  rw [physicalSourceH, physicalRootSymbol_physicalMomentum]
  unfold frozenRootSymbol FrozenTrial.cutoffH
  ring

theorem sourcePolynomialControl_h (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    SourcePolynomialControl (d := d) ε t 2 (2 * sourcePhysicalRootConstant ε a ha ^ 2)
      (physicalSourceH ε a t) := by
  have h := (sourcePolynomialControl_root (d := d) ε ha t).mul
    (contDiff_physicalRootSymbol ε ha t) (contDiff_physicalRootSymbol ε ha t)
    (sourcePhysicalRootConstant_nonneg ε ha) (sourcePhysicalRootConstant_nonneg ε ha)
    (sourcePolynomialControl_root ε ha t)
  convert h using 1 <;> first | rfl | ring

end HighDimensionalNeumannPolya
