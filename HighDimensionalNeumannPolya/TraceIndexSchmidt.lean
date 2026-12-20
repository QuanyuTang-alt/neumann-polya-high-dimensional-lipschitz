module

public import HighDimensionalNeumannPolya.UpperCountShift
public import HighDimensionalNeumannPolya.HilbertSchmidtNorm
public import Mathlib.Algebra.Order.Chebyshev

/-! Cauchy--Schwarz on positive eigenvalues only, with no
assumption on the dimension of the kernel. -/

@[expose] public noncomputable section
open Filter Set
open scoped ENNReal InnerProductSpace Topology
namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →L[ℂ] H} {n : ℕ}

theorem TraceEigenbasis.card_le (e : TraceEigenbasis A) (hc : IsTraceClass A)
    (hA : IsSelfAdjoint A) (hn : operatorPositiveIndex A ≤ n)
    (s : Finset e.ι) (hp : ∀ i ∈ s, 0 < e.val i) : s.card ≤ n := by
  classical
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he]
  let v := s.inf' he e.val / 2
  have hv : 0 < v := half_pos ((Finset.lt_inf'_iff _).mpr hp)
  let t := (e.finite_above hc hv).toFinset
  let u := t.filter (fun i => v < e.val i)
  have hu (i : e.ι) : i ∈ u ↔ v < e.val i := by
    rw [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨(e.finite_above hc hv).mem_toFinset.mpr h.le,h⟩⟩
  have hsu : s ⊆ u := fun i hi => (hu i).mpr (by
    have : 2*v ≤ e.val i := by
      unfold v
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact Finset.inf'_le _ hi
    linarith)
  refine (Finset.card_le_card hsu).trans (ENat.natCast_le_natCast.mp ?_)
  rw [← e.strict_card_index hA u hu]
  have hh := index_shift_le (T:=A) (S:=A) (l:=v) (s:=0) (by simp [hv.le])
  exact (by simpa using hh : operatorPositiveIndex (A - (v:ℂ) • 1) ≤ operatorPositiveIndex A).trans hn

theorem trace_sq_le_index_mul_hs (hc : IsTraceClass A) (hs : IsHilbertSchmidt A)
    (hA : IsSelfAdjoint A) (hn : operatorPositiveIndex A ≤ n)
    (hp : 0 ≤ (operatorTrace A).re) :
    (operatorTrace A).re ^ 2 ≤ (n:ℝ) * hilbertSchmidtNorm A ^ 2 := by
  classical
  let e := hc.eigenbasis hA
  have hsum : HasSum (fun i => e.val i ^ 2) (hilbertSchmidtNorm A ^ 2) := by
    rw [hilbertSchmidtNorm_sq]
    convert hs.hasSum_norm_sq e.b using 1
    funext i
    rw [e.eigen,norm_smul,e.b.orthonormal.norm_eq_one, mul_one,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
  suffices h : (operatorTrace A).re ≤ Real.sqrt ((n:ℝ) * hilbertSchmidtNorm A ^ 2) from
    (Real.le_sqrt hp (by positivity)).mp h
  refine le_of_tendsto (e.hasSum_val hc) (Eventually.of_forall fun s => ?_)
  let t := s.filter (fun i => 0 < e.val i)
  have ht := e.card_le hc hA hn t (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hst : ∑ i ∈ s, e.val i ≤ ∑ i ∈ t, e.val i := by
    exact Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ _)
      (fun i hi h => le_of_not_gt (fun hp => h (Finset.mem_filter.mpr ⟨hi,hp⟩)))
  refine hst.trans (Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s:=t) (f:=e.val)).trans ?_))
  exact mul_le_mul (by exact_mod_cast ht)
    ((hsum.summable.sum_le_tsum t (fun i _ => sq_nonneg _)).trans_eq hsum.tsum_eq) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg _)

end HighDimensionalNeumannPolya
