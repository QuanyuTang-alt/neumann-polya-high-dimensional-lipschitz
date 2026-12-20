module

public import HighDimensionalNeumannPolya.FrozenSourceOperators
public import HighDimensionalNeumannPolya.MidpointOverlap

/-!
Dimension-independent displacement and midpoint bounds for the actual
coordinate regularization. These are geometric inputs to the modulated
radial transport; no averaging or relative trace estimate is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

theorem sqrt_one_add_sq_sub_le (x y : ℝ) :
    |Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)| ≤ |x - y| := by
  let a := Real.sqrt (1 + x ^ 2)
  let b := Real.sqrt (1 + y ^ 2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hab2 : (a * b) ^ 2 = (1 + x ^ 2) * (1 + y ^ 2) := by
    rw [mul_pow, ha2, hb2]
  have hab : 1 + x * y ≤ a * b := by
    by_cases hxy : 1 + x * y ≤ 0
    · exact hxy.trans (mul_nonneg ha hb)
    · nlinarith only [hab2, mul_nonneg ha hb, sq_nonneg (x - y)]
  change |a - b| ≤ |x - y|
  nlinarith only [ha2, hb2, hab, sq_abs (a - b), sq_abs (x - y),
    abs_nonneg (a - b), abs_nonneg (x - y)]

theorem regularization_sub_le_coordinates (ε : ℝ≥0) (ξ η : Point d) :
    |regularization ε ξ - regularization ε η| ≤
      20 * ε * ∑ i : Fin d, decayWeight i.val *
        |physicalMomentum ξ i - physicalMomentum η i| := by
  unfold regularization
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 20 * (ε : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul, abs_of_pos (decayWeight_pos _)]
  exact mul_le_mul_of_nonneg_left (sqrt_one_add_sq_sub_le _ _)
    (decayWeight_pos _).le

theorem regularization_sub_le (ε : ℝ≥0) (ξ η : Point d) :
    |regularization ε ξ - regularization ε η| ≤
      40 * ε * ‖physicalMomentum (ξ - η)‖ := by
  have hi (i : Fin d) :
      |physicalMomentum ξ i - physicalMomentum η i| ≤ ‖physicalMomentum (ξ - η)‖ := by
    have he : physicalMomentum ξ i - physicalMomentum η i =
        physicalMomentum (ξ - η) i := by
      simp only [physicalMomentum_apply, PiLp.sub_apply]
      ring
    rw [he]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (physicalMomentum (ξ - η)) i
  have hs : (∑ i : Fin d, decayWeight i.val *
      |physicalMomentum ξ i - physicalMomentum η i|) ≤
        2 * ‖physicalMomentum (ξ - η)‖ := by
    calc
      _ ≤ ∑ i : Fin d, decayWeight i.val * ‖physicalMomentum (ξ - η)‖ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (decayWeight_pos _).le
      _ = (∑ i : Fin d, decayWeight i.val) * ‖physicalMomentum (ξ - η)‖ :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_decayWeight_le_two d) (norm_nonneg _)
  exact (regularization_sub_le_coordinates ε ξ η).trans
    ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 20 * (ε : ℝ))).trans_eq (by ring))

theorem weighted_decay_sum_sq_le (f : Fin d → ℝ) :
    (∑ i : Fin d, decayWeight i.val * f i) ^ 2 ≤
      2 * ∑ i : Fin d, decayWeight i.val * (f i) ^ 2 := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i : Fin d => decayWeight i.val * f i)
    (f := fun i : Fin d => decayWeight i.val)
    (g := fun i : Fin d => decayWeight i.val * (f i) ^ 2)
    (fun i _ => (decayWeight_pos i.val).le)
    (fun i _ => mul_nonneg (decayWeight_pos i.val).le (sq_nonneg _))
    (fun i _ => by exact le_of_eq (by ring))
  exact hcs.trans (mul_le_mul_of_nonneg_right (sum_decayWeight_le_two d)
    (Finset.sum_nonneg fun i _ => mul_nonneg (decayWeight_pos i.val).le (sq_nonneg _)))

theorem regularization_sq_le_weighted_coordinates (ε : ℝ≥0) (ξ : Point d) :
    (regularization ε ξ) ^ 2 ≤ 800 * (ε : ℝ) ^ 2 *
      ∑ i : Fin d, decayWeight i.val * (1 + (physicalMomentum ξ i) ^ 2) := by
  have h := weighted_decay_sum_sq_le
    (fun i : Fin d => Real.sqrt (1 + (physicalMomentum ξ i) ^ 2))
  simp_rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + (physicalMomentum ξ _) ^ 2)] at h
  rw [regularization, mul_pow]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg (20 * (ε : ℝ)))).trans_eq (by ring)

theorem regularization_sub_sq_le_weighted_coordinates (ε : ℝ≥0) (ξ η : Point d) :
    (regularization ε ξ - regularization ε η) ^ 2 ≤ 800 * (ε : ℝ) ^ 2 *
      ∑ i : Fin d, decayWeight i.val *
        (physicalMomentum ξ i - physicalMomentum η i) ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (regularization_sub_le_coordinates ε ξ η) 2
  rw [sq_abs, mul_pow] at h
  have hcs := weighted_decay_sum_sq_le
    (fun i : Fin d => |physicalMomentum ξ i - physicalMomentum η i|)
  simp only [sq_abs] at hcs
  exact h.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg (20 * (ε : ℝ)))).trans_eq (by ring))

theorem modulation_inner_le_regularization (ε : ℝ≥0) (r ξ : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    |⟪physicalMomentum ξ, r⟫_ℝ| ≤ regularization ε ξ / 20 := by
  have he : ⟪physicalMomentum ξ, r⟫_ℝ =
      ∑ i : Fin d, physicalMomentum ξ i * r i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [he]
  calc
    _ ≤ ∑ i : Fin d, |physicalMomentum ξ i * r i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ε * decayWeight i.val *
        Real.sqrt (1 + (physicalMomentum ξ i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact ((mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (abs_le_sqrt_one_add_sq _)
          (mul_nonneg ε.coe_nonneg (decayWeight_pos _).le))).trans_eq (by ring)
    _ = _ := by
      rw [regularization]
      simp only [← Finset.mul_sum, mul_assoc]
      ring

theorem frozenX_support_radius_sq_le (ε : ℝ≥0) {p t : ℝ}
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ p)
    (ξ : Point d) (hξ : 0 ≤ frozenXSymbol ε p t ξ) :
    ‖physicalMomentum ξ‖ ^ 2 ≤ 2 * p := by
  have hg := regularization_le ε ξ
  unfold frozenXSymbol at hξ
  nlinarith only [hp, hg, hξ, le_abs_self t, sq_nonneg (‖physicalMomentum ξ‖ / 2 - 40 * ε)]

theorem frozenX_midpoint_ge (ε : ℝ≥0) (p t : ℝ) (ξ v : Point d)
    (hξ : 0 ≤ frozenXSymbol ε p t ξ)
    (hη : 0 ≤ frozenXSymbol ε p t (ξ + v)) :
    momentumLength v ^ 2 / 8 ≤
      frozenXSymbol ε p (t + 800 * (ε : ℝ) ^ 2) (ξ + (1 / 2 : ℝ) • v) := by
  let m := ξ + (1 / 2 : ℝ) • v
  have hn1 : ‖physicalMomentum (ξ - m)‖ = momentumLength v / 2 := by
    have he : ξ - m = (- (1 / 2 : ℝ)) • v := by
      dsimp only [m]
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
    rw [he, norm_physicalMomentum, norm_smul, Real.norm_eq_abs,
      abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
    unfold momentumLength
    ring
  have hn2 : ‖physicalMomentum (ξ + v - m)‖ = momentumLength v / 2 := by
    have he : ξ + v - m = (1 / 2 : ℝ) • v := by
      dsimp only [m]
      rw [add_sub_add_left_eq_sub]
      calc
        v - (1 / 2 : ℝ) • v = (1 - 1 / 2 : ℝ) • v := by rw [sub_smul, one_smul]
        _ = _ := by norm_num
    rw [he, norm_physicalMomentum, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    unfold momentumLength
    ring
  have hg1 := (le_abs_self (regularization ε ξ - regularization ε m)).trans
    (regularization_sub_le ε ξ m)
  have hg2 := (le_abs_self (regularization ε (ξ + v) - regularization ε m)).trans
    (regularization_sub_le ε (ξ + v) m)
  rw [hn1] at hg1
  rw [hn2] at hg2
  have hid := shellX_midpoint (d := d) t ξ v
  unfold shellX at hid
  change ((d : ℝ) / 2 + t - ‖physicalMomentum m‖ ^ 2) - momentumLength v ^ 2 / 4 =
    (((d : ℝ) / 2 + t - ‖physicalMomentum ξ‖ ^ 2) +
      ((d : ℝ) / 2 + t - ‖physicalMomentum (ξ + v)‖ ^ 2)) / 2 at hid
  unfold frozenXSymbol at hξ hη ⊢
  change momentumLength v ^ 2 / 8 ≤
    p + (t + 800 * (ε : ℝ) ^ 2) + regularization ε m - ‖physicalMomentum m‖ ^ 2
  nlinarith only [hξ, hη, hg1, hg2, hid, sq_nonneg (momentumLength v - 80 * ε)]

end HighDimensionalNeumannPolya.ComplexNeumann
