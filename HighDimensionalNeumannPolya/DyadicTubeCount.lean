module

public import HighDimensionalNeumannPolya.DyadicGridOverlap
public import HighDimensionalNeumannPolya.DyadicSelectedRectangles

/-!
Counting centers in a tube. The dependence on the length in grid units
is linear, regardless of the dimension of the parameter space.
-/

@[expose] public noncomputable section
open Set
open scoped Classical

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι]

def gridNeighbors (c : ℝ) (n : ℕ) (x : EuclideanSpace ℝ ι) (M : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (dyadicGridIndex c n x i - M)
    (dyadicGridIndex c n x i + M)

theorem gridNeighbors_card (c : ℝ) (n : ℕ) (x : EuclideanSpace ℝ ι) (M : ℕ) :
    (gridNeighbors c n x M).card = (2*M+1) ^ Fintype.card ι := by
  have h (z : ℤ) : (Finset.Icc (z-M) (z+M)).card = 2*M+1 := by
    rw [Int.card_Icc]
    omega
  simp only [gridNeighbors, Fintype.card_piFinset, h, Finset.prod_const, Finset.card_univ]

theorem gridNeighbors_mem {c R : ℝ} (hc : 0 < c) (n : ℕ)
    {j : ι → ℤ} {x : EuclideanSpace ℝ ι}
    (he : ‖dyadicGridCenter c n j - x‖ ≤ R * dyadicGridWidth c n) :
    j ∈ gridNeighbors c n x (⌈R⌉₊ + 1) := by
  have hw := dyadicGridWidth_pos hc n
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := (PiLp.norm_apply_le (dyadicGridCenter c n j - x) i).trans he
  change ‖dyadicGridWidth c n * ((j i : ℝ) + 1/2) - x i‖ ≤ _ at hi
  rw [Real.norm_eq_abs] at hi
  have hlo := (le_div_iff₀ hw).mp (Int.floor_le (x i / dyadicGridWidth c n))
  have hhi := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (x i / dyadicGridWidth c n))
  have hR := mul_le_mul_of_nonneg_right (Nat.le_ceil R) hw.le
  have hu : (j i : ℝ) ≤ (dyadicGridIndex c n x i : ℝ) + ((⌈R⌉₊ : ℝ) + 1) := by
    apply le_of_mul_le_mul_right _ hw
    unfold dyadicGridIndex
    linarith only [(abs_le.mp hi).2, hhi, hR, hw]
  have hl : (dyadicGridIndex c n x i : ℝ) - ((⌈R⌉₊ : ℝ) + 1) ≤ (j i : ℝ) := by
    apply le_of_mul_le_mul_right _ hw
    unfold dyadicGridIndex
    linarith only [(abs_le.mp hi).1, hlo, hR, hw]
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem grid_segment_round {w t L : ℝ} (hw : 0 < w) (ht : |t| ≤ L) :
    ∃ k ∈ Finset.Icc (-(⌈L/w⌉₊ : ℤ) - 1) (⌈L/w⌉₊ : ℤ),
      |t - (k : ℝ) * w| ≤ w := by
  have h₁ := Int.floor_le (t/w)
  have h₂ := Int.lt_floor_add_one (t/w)
  have h₃ := Nat.le_ceil (L/w)
  have h₄ := (abs_le.mp ht)
  have hl : -(⌈L/w⌉₊ : ℝ) - 1 ≤ (⌊t/w⌋ : ℝ) := by
    linarith only [h₂, h₃, show -(L/w) ≤ t/w by
      rw [← neg_div]; exact div_le_div_of_nonneg_right h₄.1 hw.le]
  have hu := h₁.trans ((div_le_div_of_nonneg_right h₄.2 hw.le).trans h₃)
  refine ⟨⌊t/w⌋, Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hw).mp h₁))]
  linarith only [(div_lt_iff₀ hw).mp h₂]

def InGridTube (b v x : EuclideanSpace ℝ ι) (L R : ℝ) : Prop :=
  ∃ t : ℝ, |t| ≤ L ∧ ‖x - (b + t • v)‖ ≤ R

theorem dyadic_tube_count {c R L : ℝ} (hc : 0 < c) (n : ℕ)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (b v : EuclideanSpace ℝ ι) (hv : ‖v‖ ≤ 1)
    (J : Finset (ι → ℤ))
    (h : ∀ j ∈ J, InGridTube b v (dyadicGridCenter c n j) L (R * dyadicGridWidth c n)) :
    (J.card : ℝ) ≤ (2 * (L / dyadicGridWidth c n) + 4) * (2*R+7) ^ Fintype.card ι := by
  let w := dyadicGridWidth c n
  have hw : 0 < w := dyadicGridWidth_pos hc n
  let M := ⌈L/w⌉₊
  let N := ⌈R+1⌉₊+1
  let K := Finset.Icc (-(M : ℤ) - 1) (M : ℤ)
  let C (k : ℤ) := gridNeighbors c n (b + ((k : ℝ)*w) • v) N
  have hs : J ⊆ K.biUnion C := by
    intro j hj
    obtain ⟨t, ht, he⟩ := h j hj
    obtain ⟨k, hk, htk⟩ := grid_segment_round hw ht
    refine Finset.mem_biUnion.mpr ⟨k, hk, gridNeighbors_mem hc n (R := R+1) ?_⟩
    have hb : ‖(b + t • v) - (b + ((k : ℝ) * w) • v)‖ ≤ w := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul htk hv (norm_nonneg _) hw.le).trans_eq (mul_one _)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (b + t • v) _).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add he hb
  have hcard : K.card = 2*M+2 := by
    rw [show K = _ from rfl, Int.card_Icc]
    omega
  have hJ : J.card ≤ (2*M+2) * (2*N+1)^Fintype.card ι := by
    refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
    simp only [C, gridNeighbors_card, Finset.sum_const, smul_eq_mul, hcard, le_refl]
  have hM : (M : ℝ) < L/w+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : (N : ℝ) ≤ R+3 := by
    dsimp only [N]
    push_cast
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ R+1 by linarith)]
  refine (Nat.cast_le.mpr hJ : (J.card : ℝ) ≤ _).trans ?_
  push_cast
  change _ ≤ (2 * (L / w) + 4) * _
  exact mul_le_mul (by linarith only [hM]) (pow_le_pow_left₀ (by positivity)
    (by linarith only [hN]) _) (by positivity) (by positivity)

end HighDimensionalNeumannPolya
