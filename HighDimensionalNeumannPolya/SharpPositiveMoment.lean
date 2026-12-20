module

public import HighDimensionalNeumannPolya.SharpVarianceEntries
public import HighDimensionalNeumannPolya.TraceSupportLine

/-!
Section 14, the positive part inequality and its convex-test version.
The operator on the left is tested on the eigenbasis of C.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)}

namespace TraceEigenbasis

variable (e : TraceEigenbasis (sharpC Ω))

theorem sharp_convex_moment (hfinite : volume (Ω : Set (Point d)) < ∞)
    {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : ∀ᶠ x in 𝓝 0, f x = 0)
    (hb : ∀ y, 0 ≤ y → 0 ≤ f y ∧ f y ≤ y)
    (w : e.ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hm : ∀ i j, e.val i ≤ e.val j → w i ≤ w j)
    (ht : ∀ i x, f (e.val i ^ 2) + w i * (x - e.val i ^ 2) ≤ f x) :
    (∑' i, f (e.val i ^ 2)) + 2 * (∑' i, w i * e.varianceEntry i) ≤
      (operatorTrace (realTestOperator f (sharpZ Ω))).re := by
  let D := momentumDoubleCommutator 0 (sharpC Ω)
  have hc := sharpC_isTraceClass Ω hfinite
  have hD : IsTraceClass D := (momentumDoubleCommutator_trace_zero 0 hc).1
  have hs : Summable (fun i => f (e.val i ^ 2)) :=
    Summable.of_nonneg_of_le (fun i => (hb _ (sq_nonneg _)).1)
      (fun i => (hb _ (sq_nonneg _)).2) (e.summable_square hfinite)
  have hv : Summable (fun i => w i * e.varianceEntry i) :=
    summable_weighted_diagonal e.b w hw (hc.comp_right _)
  have hd := summable_weighted_diagonal e.b w hw hD
  have hpos := momentumDoubleCommutator_weighted_nonneg hc (sharpC_positive Ω) e 0 w hw hm
  have hz := sharpZ_isTraceClass Ω hfinite
  have hz' := realTestOperator_isTraceClass hz (sharpZ_selfAdjoint Ω) hf hf₀
  refine le_trans (le_add_of_nonneg_right hpos) ?_
  refine hasSum_le (fun i => ?_) ((hs.hasSum.add (hv.hasSum.mul_left 2)).add hd.hasSum)
    (hasSum_realDiagonal hz' e.b)
  have hline := realDiagonal_support_line hz (sharpZ_selfAdjoint Ω) hf (ht i) (e.norm_eq_one i)
  rw [e.diagonal_sharpZ] at hline
  refine le_trans (le_of_eq ?_) hline
  unfold D
  ring

/-- The sharp positive-part estimate at every strictly positive threshold. -/
theorem sharp_positive_part (hfinite : volume (Ω : Set (Point d)) < ∞) {r : ℝ} (hr : 0 < r) :
    (∑' i, max (e.val i ^ 2 - r ^ 2) 0) +
        2 * (∑' i, if r < e.val i then e.varianceEntry i else 0) ≤
      (operatorTrace (realTestOperator (fun x => max (x - r ^ 2) 0) (sharpZ Ω))).re := by
  let f := fun x : ℝ => max (x - r ^ 2) 0
  let w := fun i => if r < e.val i then (1 : ℝ) else 0
  have hf : Continuous f := by unfold f; fun_prop
  have hzero : ∀ᶠ x in 𝓝 0, f x = 0 :=
    (gt_mem_nhds (sq_pos_of_pos hr)).mono fun _ h => max_eq_right (sub_nonpos.mpr h.le)
  have hb (y : ℝ) (hy : 0 ≤ y) : 0 ≤ f y ∧ f y ≤ y :=
    ⟨le_max_right _ _, max_le (sub_le_self _ (sq_nonneg _)) hy⟩
  have hw (i : e.ι) : 0 ≤ w i ∧ w i ≤ 1 := by unfold w; split <;> norm_num
  have hm (i j : e.ι) (h : e.val i ≤ e.val j) : w i ≤ w j := by
    unfold w
    split_ifs <;> linarith
  have ht (i : e.ι) (x : ℝ) : f (e.val i ^ 2) + w i * (x - e.val i ^ 2) ≤ f x := by
    unfold f w
    split
    · next hi =>
      rw [max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hi.le 2))]
      linarith only [le_max_left (x - r ^ 2) 0]
    · next hi =>
      rw [max_eq_right (sub_nonpos.mpr
        (pow_le_pow_left₀ (e.nonneg (sharpC_positive Ω) i) (le_of_not_gt hi) 2)),
        zero_mul, zero_add]
      exact le_max_right _ _
  simpa only [w, ite_mul, one_mul, zero_mul, f] using
    e.sharp_convex_moment hfinite hf hzero hb w hw hm ht

end TraceEigenbasis

end HighDimensionalNeumannPolya
