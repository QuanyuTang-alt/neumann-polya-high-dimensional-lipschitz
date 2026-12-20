module

public import HighDimensionalNeumannPolya.WeightedKernelHeat
public import HighDimensionalNeumannPolya.KernelRowOperations

/-!
Outside multipliers are controlled by the endpoint polynomial weight,
not by their dimension-dependent operator norms. These estimates apply
to the actual whole-space position commutator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem HasEdgeBounds.norm_sq_le_endpoint_weight {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (x y : ℝ) :
    ‖f x‖ ^ 2 ≤ C ^ 2 * (1 + max x 0 + max y 0) ^ (2 * (M + 1)) := by
  by_cases hx : 0 < x
  · have hr : Real.sqrt x ≤ 1 + x := by
      nlinarith only [Real.sq_sqrt hx.le, Real.sqrt_nonneg x, hx,
        sq_nonneg (Real.sqrt x - 1)]
    have hb : 1 + x ≤ 1 + max x 0 + max y 0 := by
      linarith only [le_max_left x 0, le_max_right y 0]
    have hn : ‖f x‖ ≤ C * (1 + max x 0 + max y 0) ^ (M + 1) := by
      calc
        _ ≤ C * (1 + x) ^ M * Real.sqrt x := h.size x hx
        _ ≤ C * (1 + x) ^ M * (1 + x) :=
          mul_le_mul_of_nonneg_left hr (mul_nonneg h.constant_nonneg (by positivity))
        _ = C * (1 + x) ^ (M + 1) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hb _) h.constant_nonneg
    calc
      _ ≤ (C * (1 + max x 0 + max y 0) ^ (M + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm (M + 1) 2]
  · rw [h.zero x (le_of_not_gt hx), norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem shellOutsideCommutator_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {f : ℝ → ℝ} {C : ℝ} {M : ℕ} (h : HasEdgeBounds f C M) (hf : Measurable f)
    (l r : BoundedSymbol (Point d)) (K : ℝ) (N : ℕ) (t : ℝ)
    (hK : ∀ ξ η : Point d, ‖l.symbol ξ‖ ^ 2 * ‖r.symbol η‖ ^ 2 ≤
      K * (1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ (2 * N)) :
    hilbertSchmidtSq ((l.operator volume).comp
      ((positionCommutator Ω (shellProfileSymbol f C M h hf t)).comp
        (r.operator volume))) ≤ ENNReal.ofReal K * weightedPositionKernelSq Ω f N t := by
  rw [multiplierSandwich_hilbertSchmidtSq_eq l r _
    (positionCommutatorRow Ω hfinite _) _
    (positionCommutator_rows Ω hfinite _)
    (positionCommutatorRow_coeFn Ω hfinite _), weightedPositionKernelSq]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ξ
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro η
  dsimp only
  have he : ‖l.symbol ξ *
      positionCommutatorKernel Ω (shellProfileSymbol f C M h hf t) ξ η *
        r.symbol η‖ ^ 2 =
      (‖l.symbol ξ‖ ^ 2 * ‖r.symbol η‖ ^ 2) *
        (f (shellX d t ξ) - f (shellX d t η)) ^ 2 *
          ‖positionKernel Ω ξ η‖ ^ 2 := by
    simp only [positionCommutatorKernel, shellProfileSymbol, norm_mul, mul_pow,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [he]
  apply (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hK ξ η) (sq_nonneg _)) (sq_nonneg _))).trans
  have hw : 0 ≤
      (1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ (2 * N) *
        (f (shellX d t ξ) - f (shellX d t η)) ^ 2 *
          ‖positionKernel Ω ξ η‖ ^ 2 := by positivity
  exact le_of_eq (by rw [← ENNReal.ofReal_mul' hw]; congr 1; ring)

def unitSymbol : BoundedSymbol (Point d) where
  symbol := fun _ => 1
  measurable := measurable_const
  bound := 1
  norm_le _ := by simp only [norm_one, NNReal.coe_one, le_refl]

theorem unitSymbol_operator :
    (unitSymbol (d := d)).operator volume = ContinuousLinearMap.id ℂ (FreeL2 d) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact (unitSymbol.operator_coeFn volume f).trans
    (Filter.Eventually.of_forall fun _ => one_mul _)

theorem shellLeftFactorCommutator_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {f b : ℝ → ℝ} {C D : ℝ} {M L : ℕ}
    (h : HasEdgeBounds f C M) (hb : HasEdgeBounds b D L)
    (hf : Measurable f) (hbm : Measurable b) (t : ℝ) :
    hilbertSchmidtSq ((shellProfileMultiplier b D L hb hbm t).comp
      (positionCommutator Ω (shellProfileSymbol f C M h hf t))) ≤
        ENNReal.ofReal (D ^ 2) * weightedPositionKernelSq Ω f (L + 1) t := by
  have he := shellOutsideCommutator_hilbertSchmidtSq_le Ω hfinite h hf
    (shellProfileSymbol b D L hb hbm t) unitSymbol (D ^ 2) (L + 1) t (fun ξ η => by
      simpa only [shellProfileSymbol, unitSymbol, norm_one, one_pow, mul_one,
        Complex.norm_real] using
        hb.norm_sq_le_endpoint_weight (shellX d t ξ) (shellX d t η))
  simpa only [unitSymbol_operator, ContinuousLinearMap.comp_id,
    shellProfileMultiplier] using he

theorem shellRightFactorCommutator_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {f b : ℝ → ℝ} {C D : ℝ} {M L : ℕ}
    (h : HasEdgeBounds f C M) (hb : HasEdgeBounds b D L)
    (hf : Measurable f) (hbm : Measurable b) (t : ℝ) :
    hilbertSchmidtSq ((positionCommutator Ω (shellProfileSymbol f C M h hf t)).comp
      (shellProfileMultiplier b D L hb hbm t)) ≤
        ENNReal.ofReal (D ^ 2) * weightedPositionKernelSq Ω f (L + 1) t := by
  have he := shellOutsideCommutator_hilbertSchmidtSq_le Ω hfinite h hf
    unitSymbol (shellProfileSymbol b D L hb hbm t) (D ^ 2) (L + 1) t (fun ξ η => by
      have hb' := hb.norm_sq_le_endpoint_weight (shellX d t η) (shellX d t ξ)
      simpa only [shellProfileSymbol, unitSymbol, norm_one, one_pow, one_mul,
        Complex.norm_real, add_right_comm (1 : ℝ)] using hb')
  simpa only [unitSymbol_operator, ContinuousLinearMap.id_comp,
    shellProfileMultiplier] using he

theorem shellLeftFactorCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d)))
    {f b : ℝ → ℝ} {C D : ℝ} {M L : ℕ}
    (h : HasEdgeBounds f C M) (hb : HasEdgeBounds b D L)
    (hf : Measurable f) (hbm : Measurable b) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq ((shellProfileMultiplier b D L hb hbm t).comp
      (positionCommutator Ω (shellProfileSymbol f C M h hf t))) ≤
        ENNReal.ofReal (D ^ 2 * weightedEdgeHeatConstant C M (L + 1) * Real.exp 1 *
          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4)) := by
  apply (shellLeftFactorCommutator_hilbertSchmidtSq_le Ω hfinite h hb hf hbm t).trans
  have he := mul_le_mul_right (weightedPositionKernelSq_heat_le Ω hfinite hpos h hf
    hd ht ht1 (L + 1)) (ENNReal.ofReal (D ^ 2))
  rw [← ENNReal.ofReal_mul (sq_nonneg D)] at he
  exact he.trans_eq (congrArg ENNReal.ofReal (by ring))

theorem shellRightFactorCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d)))
    {f b : ℝ → ℝ} {C D : ℝ} {M L : ℕ}
    (h : HasEdgeBounds f C M) (hb : HasEdgeBounds b D L)
    (hf : Measurable f) (hbm : Measurable b) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq ((positionCommutator Ω (shellProfileSymbol f C M h hf t)).comp
      (shellProfileMultiplier b D L hb hbm t)) ≤
        ENNReal.ofReal (D ^ 2 * weightedEdgeHeatConstant C M (L + 1) * Real.exp 1 *
          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4)) := by
  apply (shellRightFactorCommutator_hilbertSchmidtSq_le Ω hfinite h hb hf hbm t).trans
  have he := mul_le_mul_right (weightedPositionKernelSq_heat_le Ω hfinite hpos h hf
    hd ht ht1 (L + 1)) (ENNReal.ofReal (D ^ 2))
  rw [← ENNReal.ofReal_mul (sq_nonneg D)] at he
  exact he.trans_eq (congrArg ENNReal.ofReal (by ring))

end HighDimensionalNeumannPolya
