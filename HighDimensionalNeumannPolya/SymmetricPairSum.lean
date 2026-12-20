module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
An absolutely convergent symmetric double sum. The weights include
both hard upper spectral projections and smooth increasing cutoffs.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {ι : Type*}

theorem monotone_pair_sum_nonneg (a w : ι → ℝ) (k : ι → ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hm : ∀ i j, a i ≤ a j → w i ≤ w j)
    (hk : ∀ i j, 0 ≤ k i j) (hs : ∀ i j, k i j = k j i)
    (hi : Summable (fun p : ι × ι => a p.1 * k p.1 p.2)) :
    0 ≤ ∑' i, ∑' j, w i * ((a i - a j) * k i j) := by
  let g := fun p : ι × ι => w p.1 * ((a p.1 - a p.2) * k p.1 p.2)
  have h1 : Summable (fun p : ι × ι => w p.1 * (a p.1 * k p.1 p.2)) :=
    .of_nonneg_of_le (fun _ => mul_nonneg (hw _).1 (mul_nonneg (ha _) (hk _ _)))
      (fun _ => mul_le_of_le_one_left (mul_nonneg (ha _) (hk _ _)) (hw _).2) hi
  have h2 : Summable (fun p : ι × ι => w p.1 * (a p.2 * k p.1 p.2)) := by
    refine Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (hw _).1 (mul_nonneg (ha _) (hk _ _))) ?_ hi.prod_symm
    rintro ⟨i,j⟩
    dsimp only [Prod.swap]
    rw [hs i j]
    exact mul_le_of_le_one_left (mul_nonneg (ha _) (hk _ _)) (hw _).2
  have hg : Summable g := by
    simpa only [g, sub_mul, mul_sub] using h1.sub h2
  have hnn : ∀ p : ι × ι, 0 ≤ g p + g p.swap := by
    rintro ⟨i,j⟩
    dsimp only [g, Prod.swap]
    rw [hs j i, show w i * ((a i - a j) * k i j) + w j * ((a j - a i) * k i j) =
      (w i - w j) * (a i - a j) * k i j by ring]
    refine mul_nonneg ?_ (hk _ _)
    rcases le_total (a i) (a j) with hij|hji
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm i j hij)) (sub_nonpos.mpr hij)
    · exact mul_nonneg (sub_nonneg.mpr (hm j i hji)) (sub_nonneg.mpr hji)
  have hn := (hg.hasSum.add hg.prod_symm.hasSum).nonneg hnn
  have he : (∑' p : ι × ι, g p.swap) = ∑' p, g p := (Equiv.prodComm ι ι).tsum_eq g
  rw [he] at hn
  have hzero : 0 ≤ ∑' p, g p := by linarith
  exact hg.tsum_prod ▸ hzero

end HighDimensionalNeumannPolya
