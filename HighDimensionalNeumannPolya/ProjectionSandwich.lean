module

public import HighDimensionalNeumannPolya.KernelSandwich
public import HighDimensionalNeumannPolya.PositionComplement
public import HighDimensionalNeumannPolya.HilbertSchmidtPairing

/-!
The projected middle commutator in the perturbation is bounded using
`A R = A - R A`. Endpoint weights retain the dimension-independent
estimate for its square-root outside factors.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem hilbertSchmidtSq_comp_contraction_right (A R : FreeL2 d →L[ℂ] FreeL2 d)
    (hR : ∀ f, ‖R f‖ ≤ ‖f‖) :
    hilbertSchmidtSq (A.comp R) ≤ hilbertSchmidtSq A := by
  have hn : ‖R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (fun f => by simpa only [one_mul] using hR f)
  have hs : ENNReal.ofReal (‖R‖ ^ 2) ≤ 1 := by
    simpa only [one_pow, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  exact (hilbertSchmidtSq_comp_right_le (H := FreeL2 d) (K := FreeL2 d)
    (L := FreeL2 d) A R).trans ((mul_le_mul_left hs _).trans_eq (one_mul _))

theorem operatorCommutator_mul_projection (m R : FreeL2 d →L[ℂ] FreeL2 d)
    (hR : R * R = R) :
    (m * R - R * m) * R = (m * R - R * m) - R * (m * R - R * m) := by
  rw [sub_mul, mul_sub, mul_assoc m R R, hR, ← mul_assoc R R m, hR]
  simp only [mul_assoc]
  abel

theorem projectedCommutatorSandwich_hilbertSchmidtSq_scaled_le
    (k u x : BoundedSymbol (Point d)) (R A : FreeL2 d →L[ℂ] FreeL2 d)
    (hR : ∀ f, ‖R f‖ ≤ ‖f‖) (hAR : A.comp R = A - R.comp A)
    (a : Point d → FreeL2 d)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hkx : ∀ ξ η, ‖k.symbol ξ‖ ^ 2 * ‖u.symbol η‖ ^ 2 ≤
      C * (‖x.symbol ξ‖ ^ 2 + ‖x.symbol η‖ ^ 2)) :
    hilbertSchmidtSq ((k.operator volume).comp ((A.comp R).comp (u.operator volume))) ≤
      ENNReal.ofReal C * (hilbertSchmidtSq ((x.operator volume).comp A) +
        4 * hilbertSchmidtSq (A.comp (x.operator volume))) := by
  let ar : Point d → FreeL2 d := fun ξ => R.adjoint (a ξ)
  have har : ∀ f, A.comp R f =ᵐ[volume] fun ξ => ⟪ar ξ, f⟫_ℂ := by
    intro f
    change A (R f) =ᵐ[volume] _
    simpa only [ar, ContinuousLinearMap.adjoint_inner_left] using hrow (R f)
  have harK : ∀ ξ, ar ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) ((starRingEnd ℂ) (ar ξ η)) :=
    fun _ => Filter.Eventually.of_forall fun _ => (starRingEnd_self_apply _).symm
  have he := multiplierSandwich_hilbertSchmidtSq_endpoint_scaled_le k u x (A.comp R) ar
    (fun ξ η => (starRingEnd ℂ) (ar ξ η)) har harK hC hkx
  have hl : hilbertSchmidtSq ((x.operator volume).comp (A.comp R)) ≤
      hilbertSchmidtSq ((x.operator volume).comp A) := by
    rw [← ContinuousLinearMap.comp_assoc]
    exact hilbertSchmidtSq_comp_contraction_right _ R hR
  have hr : hilbertSchmidtSq ((A.comp R).comp (x.operator volume)) ≤
      4 * hilbertSchmidtSq (A.comp (x.operator volume)) := by
    rw [hAR, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, sub_eq_add_neg]
    apply (hilbertSchmidtSq_add_le _ _).trans
    rw [hilbertSchmidtSq_neg]
    have hleft : hilbertSchmidtSq (R.comp (A.comp (x.operator volume))) ≤
        hilbertSchmidtSq (A.comp (x.operator volume)) :=
      hilbertSchmidtSq_mono fun f => hR (A (x.operator volume f))
    calc
      2 * (hilbertSchmidtSq (A.comp (x.operator volume)) +
          hilbertSchmidtSq (R.comp (A.comp (x.operator volume)))) ≤
        2 * (hilbertSchmidtSq (A.comp (x.operator volume)) +
          hilbertSchmidtSq (A.comp (x.operator volume))) :=
        mul_le_mul_right (add_le_add le_rfl hleft) 2
      _ = _ := by ring
  exact he.trans (mul_le_mul_right (add_le_add hl hr) _)

theorem projectedCommutatorSandwich_hilbertSchmidtSq_le
    (k u x : BoundedSymbol (Point d)) (R A : FreeL2 d →L[ℂ] FreeL2 d)
    (hR : ∀ f, ‖R f‖ ≤ ‖f‖) (hAR : A.comp R = A - R.comp A)
    (a : Point d → FreeL2 d)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    (hkx : ∀ ξ η, ‖k.symbol ξ‖ ^ 2 * ‖u.symbol η‖ ^ 2 ≤
      ‖x.symbol ξ‖ ^ 2 + ‖x.symbol η‖ ^ 2) :
    hilbertSchmidtSq ((k.operator volume).comp ((A.comp R).comp (u.operator volume))) ≤
      hilbertSchmidtSq ((x.operator volume).comp A) +
        4 * hilbertSchmidtSq (A.comp (x.operator volume)) := by
  simpa only [one_mul, ENNReal.ofReal_one] using
    projectedCommutatorSandwich_hilbertSchmidtSq_scaled_le k u x R A hR hAR a hrow
      (by norm_num : (0 : ℝ) ≤ 1) (by simpa only [one_mul] using hkx)

def shellPositiveSymbol (t : ℝ) : BoundedSymbol (Point d) where
  symbol := fun ξ => ((max (shellX d t ξ) 0 : ℝ) : ℂ)
  measurable := Complex.measurable_ofReal.comp
    ((continuous_shellX d t).measurable.max measurable_const)
  bound := ⟨max ((d : ℝ) / 2 + t) 0, le_max_right _ _⟩
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (shellX_le_energy t ξ) le_rfl

theorem shellRootSymbol_sq_le_positive {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (t : ℝ) (ξ : Point d) :
    ‖(shellProfileSymbol k C 0 h hk t).symbol ξ‖ ^ 2 ≤ max (shellX d t ξ) 0 := by
  change ‖(k (shellX d t ξ) : ℂ)‖ ^ 2 ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]
  by_cases hx : 0 < shellX d t ξ
  · rw [max_eq_left hx.le]
    have hr := pow_le_pow_left₀ (abs_nonneg _) (hroot (shellX d t ξ)) 2
    exact hr.trans_eq (Real.sq_sqrt hx.le)
  · rw [h.zero _ (le_of_not_gt hx), abs_zero, zero_pow (by decide : 2 ≠ 0)]
    exact le_max_right _ _

theorem shellRootSymbol_endpoint_bound {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (t : ℝ) (ξ η : Point d) :
    ‖(shellProfileSymbol k C 0 h hk t).symbol ξ‖ ^ 2 *
      ‖(shellProfileSymbol k C 0 h hk t).symbol η‖ ^ 2 ≤
        ‖(shellPositiveSymbol t).symbol ξ‖ ^ 2 +
          ‖(shellPositiveSymbol t).symbol η‖ ^ 2 := by
  have hp := mul_le_mul (shellRootSymbol_sq_le_positive h hk hroot t ξ)
    (shellRootSymbol_sq_le_positive h hk hroot t η) (sq_nonneg _)
    (le_max_right _ _)
  simp only [shellPositiveSymbol, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact hp.trans (by
    nlinarith only [sq_nonneg (max (shellX d t ξ) 0 - max (shellX d t η) 0),
      sq_nonneg (max (shellX d t ξ) 0), sq_nonneg (max (shellX d t η) 0)])

theorem shellPositiveCommutator_left_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (t : ℝ) :
    hilbertSchmidtSq (((shellPositiveSymbol t).operator volume).comp
      (positionCommutator Ω (shellProfileSymbol f C M h hf t))) ≤
        weightedPositionKernelSq Ω f 1 t := by
  have he := shellOutsideCommutator_hilbertSchmidtSq_le Ω hfinite h hf
    (shellPositiveSymbol t) unitSymbol 1 1 t (fun ξ η => by
      simp only [shellPositiveSymbol, unitSymbol, norm_one, one_pow, mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, one_mul]
      exact pow_le_pow_left₀ (le_max_right _ _) (by
        linarith only [le_max_right (shellX d t η) 0]) 2)
  simpa only [unitSymbol_operator, ContinuousLinearMap.comp_id,
    ENNReal.ofReal_one, one_mul] using he

theorem shellPositiveCommutator_right_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (t : ℝ) :
    hilbertSchmidtSq ((positionCommutator Ω (shellProfileSymbol f C M h hf t)).comp
      ((shellPositiveSymbol t).operator volume)) ≤ weightedPositionKernelSq Ω f 1 t := by
  have he := shellOutsideCommutator_hilbertSchmidtSq_le Ω hfinite h hf
    unitSymbol (shellPositiveSymbol t) 1 1 t (fun ξ η => by
      simp only [shellPositiveSymbol, unitSymbol, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Nat.mul_one]
      exact pow_le_pow_left₀ (le_max_right _ _) (by
        linarith only [le_max_right (shellX d t ξ) 0]) 2)
  simpa only [unitSymbol_operator, ContinuousLinearMap.id_comp,
    ENNReal.ofReal_one, one_mul] using he

theorem rootProjectedCommutator_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {k f : ℝ → ℝ} {C D : ℝ} {M : ℕ}
    (hk : HasEdgeBounds k C 0) (hf : HasEdgeBounds f D M)
    (hkm : Measurable k) (hfm : Measurable f)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (t : ℝ) :
    let K := (shellProfileSymbol k C 0 hk hkm t).operator volume
    let A := positionCommutator Ω (shellProfileSymbol f D M hf hfm t)
    hilbertSchmidtSq (K.comp ((A.comp (positionProjection Ω)).comp K)) ≤
      5 * weightedPositionKernelSq Ω f 1 t := by
  dsimp only
  have hAR : (positionCommutator Ω (shellProfileSymbol f D M hf hfm t)).comp
      (positionProjection Ω) = positionCommutator Ω (shellProfileSymbol f D M hf hfm t) -
        (positionProjection Ω).comp
          (positionCommutator Ω (shellProfileSymbol f D M hf hfm t)) :=
    operatorCommutator_mul_projection _ _ (positionProjection_idempotent Ω)
  have he := projectedCommutatorSandwich_hilbertSchmidtSq_le
    (shellProfileSymbol k C 0 hk hkm t) (shellProfileSymbol k C 0 hk hkm t)
    (shellPositiveSymbol t) (positionProjection Ω) _
    (norm_positionProjection_apply_le Ω) hAR (positionCommutatorRow Ω hfinite _)
    (positionCommutator_rows Ω hfinite _)
    (shellRootSymbol_endpoint_bound hk hkm hroot t)
  apply he.trans
  calc
    _ ≤ weightedPositionKernelSq Ω f 1 t + 4 * weightedPositionKernelSq Ω f 1 t :=
      add_le_add (shellPositiveCommutator_left_le Ω hfinite hf hfm t)
        (mul_le_mul_right (shellPositiveCommutator_right_le Ω hfinite hf hfm t) 4)
    _ = _ := by ring

theorem rootProjectedCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d)))
    {k f : ℝ → ℝ} {C D : ℝ} {M : ℕ}
    (hk : HasEdgeBounds k C 0) (hf : HasEdgeBounds f D M)
    (hkm : Measurable k) (hfm : Measurable f)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let K := (shellProfileSymbol k C 0 hk hkm t).operator volume
    let A := positionCommutator Ω (shellProfileSymbol f D M hf hfm t)
    hilbertSchmidtSq (K.comp ((A.comp (positionProjection Ω)).comp K)) ≤
      ENNReal.ofReal (5 * weightedEdgeHeatConstant D M 1 * Real.exp 1 *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4)) := by
  dsimp only
  apply (rootProjectedCommutator_hilbertSchmidtSq_le Ω hfinite hk hf hkm hfm hroot t).trans
  have he := mul_le_mul_right
    (weightedPositionKernelSq_heat_le Ω hfinite hpos hf hfm hd ht ht1 1)
      (ENNReal.ofReal 5)
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)] at he
  rw [show ENNReal.ofReal (5 : ℝ) = (5 : ℝ≥0∞) by norm_num] at he
  exact he.trans_eq (congrArg ENNReal.ofReal (by ring))

end HighDimensionalNeumannPolya
