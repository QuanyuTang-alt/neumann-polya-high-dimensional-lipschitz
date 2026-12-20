module

public import HighDimensionalNeumannPolya.ProjectionSandwich

/-!
The two actual position channels share the same weighted commutator
estimates. The complementary channel uses the negative of the genuine
position commutator row; it is not represented by a fictitious
integrable kernel for the identity operator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

inductive PositionChannel
  | inside
  | outside
  deriving DecidableEq

variable {d : ℕ}

def channelProjection (Ω : Opens (Point d)) : PositionChannel → FreeL2 d →L[ℂ] FreeL2 d
  | .inside => positionProjection Ω
  | .outside => positionComplement Ω

def channelCommutator (Ω : Opens (Point d)) (b : PositionChannel)
    (m : BoundedSymbol (Point d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  multiplierCommutator m (channelProjection Ω b)

theorem channelProjection_contraction (Ω : Opens (Point d)) (b : PositionChannel)
    (f : FreeL2 d) : ‖channelProjection Ω b f‖ ≤ ‖f‖ := by
  cases b with
  | inside => exact norm_positionProjection_apply_le Ω f
  | outside => exact norm_positionComplement_apply_le Ω f

theorem channelProjection_idempotent (Ω : Opens (Point d)) (b : PositionChannel) :
    channelProjection Ω b * channelProjection Ω b = channelProjection Ω b := by
  cases b with
  | inside => exact positionProjection_idempotent Ω
  | outside => exact positionComplement_idempotent Ω

theorem channelCommutator_inside (Ω : Opens (Point d)) (m : BoundedSymbol (Point d)) :
    channelCommutator Ω .inside m = positionCommutator Ω m := rfl

theorem channelCommutator_outside (Ω : Opens (Point d)) (m : BoundedSymbol (Point d)) :
    channelCommutator Ω .outside m = -positionCommutator Ω m :=
  multiplierCommutator_positionComplement Ω m

def channelCommutatorRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d)) :
    PositionChannel → Point d → FreeL2 d
  | .inside => positionCommutatorRow Ω hfinite m
  | .outside => fun ξ => -positionCommutatorRow Ω hfinite m ξ

theorem channelCommutator_rows (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (b : PositionChannel)
    (m : BoundedSymbol (Point d)) (f : FreeL2 d) :
    channelCommutator Ω b m f =ᵐ[volume]
      fun ξ => ⟪channelCommutatorRow Ω hfinite m b ξ, f⟫_ℂ := by
  cases b with
  | inside => exact positionCommutator_rows Ω hfinite m f
  | outside =>
    rw [channelCommutator_outside]
    change -positionCommutator Ω m f =ᵐ[volume] _
    filter_upwards [Lp.coeFn_neg (positionCommutator Ω m f),
      positionCommutator_rows Ω hfinite m f] with ξ hn ha
    rw [hn]
    change -positionCommutator Ω m f ξ =
      ⟪-positionCommutatorRow Ω hfinite m ξ, f⟫_ℂ
    rw [ha, inner_neg_left]

theorem channelCommutator_mul_projection (Ω : Opens (Point d)) (b : PositionChannel)
    (m : BoundedSymbol (Point d)) :
    (channelCommutator Ω b m).comp (channelProjection Ω b) =
      channelCommutator Ω b m -
        (channelProjection Ω b).comp (channelCommutator Ω b m) :=
  operatorCommutator_mul_projection _ _ (channelProjection_idempotent Ω b)

theorem channelOutsideCommutator_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (b : PositionChannel)
    {f : ℝ → ℝ} {C : ℝ} {M : ℕ} (h : HasEdgeBounds f C M) (hf : Measurable f)
    (l r : BoundedSymbol (Point d)) (K : ℝ) (N : ℕ) (t : ℝ)
    (hK : ∀ ξ η : Point d, ‖l.symbol ξ‖ ^ 2 * ‖r.symbol η‖ ^ 2 ≤
      K * (1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ (2 * N)) :
    hilbertSchmidtSq ((l.operator volume).comp
      ((channelCommutator Ω b (shellProfileSymbol f C M h hf t)).comp
        (r.operator volume))) ≤ ENNReal.ofReal K * weightedPositionKernelSq Ω f N t := by
  cases b with
  | inside => exact shellOutsideCommutator_hilbertSchmidtSq_le Ω hfinite h hf l r K N t hK
  | outside =>
    rw [channelCommutator_outside, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_neg, hilbertSchmidtSq_neg]
    exact shellOutsideCommutator_hilbertSchmidtSq_le Ω hfinite h hf l r K N t hK

def shellOnePositiveSymbol (t : ℝ) : BoundedSymbol (Point d) where
  symbol := fun ξ => ((1 + max (shellX d t ξ) 0 : ℝ) : ℂ)
  measurable := Complex.measurable_ofReal.comp
    (measurable_const.add ((continuous_shellX d t).measurable.max measurable_const))
  bound := ⟨1 + max ((d : ℝ) / 2 + t) 0, by
    linarith only [le_max_right ((d : ℝ) / 2 + t) 0]⟩
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      linarith only [le_max_right (shellX d t ξ) 0] : 0 ≤ 1 + max (shellX d t ξ) 0)]
    exact add_le_add le_rfl (max_le_max (shellX_le_energy t ξ) le_rfl)

theorem channelOnePositiveCommutator_left_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (b : PositionChannel)
    {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (t : ℝ) :
    hilbertSchmidtSq (((shellOnePositiveSymbol t).operator volume).comp
      (channelCommutator Ω b (shellProfileSymbol f C M h hf t))) ≤
        weightedPositionKernelSq Ω f 1 t := by
  have he := channelOutsideCommutator_hilbertSchmidtSq_le Ω hfinite b h hf
    (shellOnePositiveSymbol t) unitSymbol 1 1 t (fun ξ η => by
      simp only [shellOnePositiveSymbol, unitSymbol, norm_one, one_pow, mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, one_mul]
      exact pow_le_pow_left₀ (by
        linarith only [le_max_right (shellX d t ξ) 0])
        (by linarith only [le_max_right (shellX d t η) 0]) 2)
  simpa only [unitSymbol_operator, ContinuousLinearMap.comp_id,
    ENNReal.ofReal_one, one_mul] using he

theorem channelOnePositiveCommutator_right_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (b : PositionChannel)
    {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (t : ℝ) :
    hilbertSchmidtSq ((channelCommutator Ω b (shellProfileSymbol f C M h hf t)).comp
      ((shellOnePositiveSymbol t).operator volume)) ≤ weightedPositionKernelSq Ω f 1 t := by
  have he := channelOutsideCommutator_hilbertSchmidtSq_le Ω hfinite b h hf
    unitSymbol (shellOnePositiveSymbol t) 1 1 t (fun ξ η => by
      simp only [shellOnePositiveSymbol, unitSymbol, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Nat.mul_one]
      exact pow_le_pow_left₀ (by
        linarith only [le_max_right (shellX d t η) 0])
        (by linarith only [le_max_right (shellX d t ξ) 0]) 2)
  simpa only [unitSymbol_operator, ContinuousLinearMap.id_comp,
    ENNReal.ofReal_one, one_mul] using he

theorem channelProjectedCommutator_endpoint_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (b : PositionChannel)
    {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f)
    (l r : BoundedSymbol (Point d)) {K : ℝ} (hK : 0 ≤ K) (t : ℝ)
    (hlr : ∀ ξ η, ‖l.symbol ξ‖ ^ 2 * ‖r.symbol η‖ ^ 2 ≤
      K * (‖(shellOnePositiveSymbol t).symbol ξ‖ ^ 2 +
        ‖(shellOnePositiveSymbol t).symbol η‖ ^ 2)) :
    hilbertSchmidtSq ((l.operator volume).comp
      (((channelCommutator Ω b (shellProfileSymbol f C M h hf t)).comp
        (channelProjection Ω b)).comp (r.operator volume))) ≤
      ENNReal.ofReal (5 * K) * weightedPositionKernelSq Ω f 1 t := by
  have he := projectedCommutatorSandwich_hilbertSchmidtSq_scaled_le
    l r (shellOnePositiveSymbol t) (channelProjection Ω b)
    (channelCommutator Ω b (shellProfileSymbol f C M h hf t))
    (channelProjection_contraction Ω b)
    (channelCommutator_mul_projection Ω b (shellProfileSymbol f C M h hf t))
    (channelCommutatorRow Ω hfinite (shellProfileSymbol f C M h hf t) b)
    (channelCommutator_rows Ω hfinite b (shellProfileSymbol f C M h hf t))
    hK hlr
  apply he.trans
  calc
    _ ≤ ENNReal.ofReal K * (weightedPositionKernelSq Ω f 1 t +
        4 * weightedPositionKernelSq Ω f 1 t) :=
      mul_le_mul_right (add_le_add (channelOnePositiveCommutator_left_le Ω hfinite b h hf t)
        (mul_le_mul_right (channelOnePositiveCommutator_right_le Ω hfinite b h hf t) 4)) _
    _ = _ := by
      rw [show weightedPositionKernelSq Ω f 1 t +
        4 * weightedPositionKernelSq Ω f 1 t = 5 * weightedPositionKernelSq Ω f 1 t by ring]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
      ring

theorem channelLeftFactorCommutator_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (b : PositionChannel)
    {f k : ℝ → ℝ} {C D : ℝ} {M L : ℕ}
    (h : HasEdgeBounds f C M) (hk : HasEdgeBounds k D L)
    (hf : Measurable f) (hkm : Measurable k) (t : ℝ) :
    hilbertSchmidtSq ((shellProfileMultiplier k D L hk hkm t).comp
      (channelCommutator Ω b (shellProfileSymbol f C M h hf t))) ≤
        ENNReal.ofReal (D ^ 2) * weightedPositionKernelSq Ω f (L + 1) t := by
  have he := channelOutsideCommutator_hilbertSchmidtSq_le Ω hfinite b h hf
    (shellProfileSymbol k D L hk hkm t) unitSymbol (D ^ 2) (L + 1) t (fun ξ η => by
      simpa only [shellProfileSymbol, unitSymbol, norm_one, one_pow, mul_one,
        Complex.norm_real] using
        hk.norm_sq_le_endpoint_weight (shellX d t ξ) (shellX d t η))
  simpa only [unitSymbol_operator, ContinuousLinearMap.comp_id,
    shellProfileMultiplier] using he

theorem channelProjectedRootCommutator_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (b : PositionChannel)
    {f k : ℝ → ℝ} {C D : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hk : HasEdgeBounds k D 0)
    (hf : Measurable f) (hkm : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (t : ℝ) :
    let K := (shellProfileSymbol k D 0 hk hkm t).operator volume
    let A := channelCommutator Ω b (shellProfileSymbol f C M h hf t)
    hilbertSchmidtSq (K.comp ((A.comp (channelProjection Ω b)).comp K)) ≤
      5 * weightedPositionKernelSq Ω f 1 t := by
  dsimp only
  have he := channelProjectedCommutator_endpoint_le Ω hfinite b h hf
    (shellProfileSymbol k D 0 hk hkm t) (shellProfileSymbol k D 0 hk hkm t)
    (by norm_num : (0 : ℝ) ≤ 1) t (fun ξ η => by
      rw [one_mul]
      apply (shellRootSymbol_endpoint_bound hk hkm hroot t ξ η).trans
      simp only [shellPositiveSymbol, shellOnePositiveSymbol, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      nlinarith only [le_max_right (shellX d t ξ) 0, le_max_right (shellX d t η) 0])
  simpa only [mul_one, ENNReal.ofReal_ofNat] using he

end HighDimensionalNeumannPolya
