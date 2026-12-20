module

public import HighDimensionalNeumannPolya.SharpVarianceEntries
public import HighDimensionalNeumannPolya.StrictTraceIndex
public import HighDimensionalNeumannPolya.HilbertSchmidtBasis

/-! Project off the finitely many eigenvectors above a positive
threshold. This retains the entire kernel at zero. -/

@[expose] public noncomputable section
open Set
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →L[ℂ] H} {q : ℝ}

omit [CompleteSpace H] in
theorem operator_ext_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {T S : H →L[ℂ] H} (h : ∀ i, T (b i) = S (b i)) : T = S := by
  apply ContinuousLinearMap.ext
  intro u
  exact (T.hasSum (b.hasSum_repr u)).unique
    ((S.hasSum (b.hasSum_repr u)).congr_fun fun i => by rw [map_smul,map_smul,h])

namespace TraceEigenbasis
variable (e : TraceEigenbasis A) (hc : IsTraceClass A) (hq : 0 < q)

def highSet : Finset e.ι := by
  classical
  exact (e.finite_above hc hq).toFinset.filter (fun i => q < e.val i)

theorem mem_highSet (i : e.ι) : i ∈ e.highSet hc hq ↔ q < e.val i := by
  rw [highSet,Finset.mem_filter]
  exact ⟨And.right,fun hi => ⟨(e.finite_above hc hq).mem_toFinset.mpr hi.le,hi⟩⟩

def low : H →L[ℂ] H :=
  1 - ∑ i ∈ e.highSet hc hq, InnerProductSpace.rankOne ℂ (e.b i) (e.b i)

theorem low_basis (i : e.ι) :
    e.low hc hq (e.b i) = if e.val i ≤ q then e.b i else 0 := by
  classical
  rw [low,sub_apply,one_apply_eq_self,sum_apply]
  by_cases h : e.val i ≤ q
  · rw [ite_eq_left h,Finset.sum_eq_zero,sub_zero]
    intro j hj
    have hji : j ≠ i := fun he => h.not_gt (he ▸ (e.mem_highSet hc hq j).mp hj)
    rw [InnerProductSpace.rankOne_apply,e.b.orthonormal.inner_eq_zero hji,zero_smul]
  have hi := (e.mem_highSet hc hq i).mpr (lt_of_not_ge h)
  rw [ite_eq_right h,Finset.sum_eq_single_of_mem i hi]
  · rw [InnerProductSpace.rankOne_apply,inner_self_eq_norm_sq_to_K,e.norm_eq_one]
    simp
  · intro j _ hji
    rw [InnerProductSpace.rankOne_apply,e.b.orthonormal.inner_eq_zero hji,zero_smul]

theorem low_self : IsSelfAdjoint (e.low hc hq) := by
  unfold low
  apply (IsSelfAdjoint.one _).sub
  apply isSelfAdjoint_sum
  intro i _
  exact InnerProductSpace.adjoint_rankOne _ _

theorem low_mul : e.low hc hq * e.low hc hq = e.low hc hq := by
  apply operator_ext_hilbertBasis e.b
  intro i
  rw [mul_apply_eq_comp,e.low_basis]
  split <;> simp_all only [e.low_basis,ite_true,map_zero]

theorem low_comm : e.low hc hq * A = A * e.low hc hq := by
  apply operator_ext_hilbertBasis e.b
  intro i
  rw [mul_apply_eq_comp,mul_apply_eq_comp,e.eigen,map_smul,e.low_basis]
  split <;> simp only [e.eigen,smul_zero,map_zero]

theorem low_norm_sq (x : H) :
    ‖e.low hc hq x‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ e.highSet hc hq, ‖⟪e.b i,x⟫_ℂ‖ ^ 2 := by
  have he : ⟪e.low hc hq x,e.low hc hq x⟫_ℂ = ⟪x,e.low hc hq x⟫_ℂ := by
    exact ((e.low_self hc hq).isSymmetric x (e.low hc hq x)).trans
      (congrArg (fun T : H →L[ℂ] H => ⟪x,T x⟫_ℂ) (e.low_mul hc hq))
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),he,low,sub_apply,one_apply_eq_self,
    inner_sub_right,map_sub,inner_self_eq_norm_sq,sum_apply,inner_sum,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [InnerProductSpace.rankOne_apply,inner_smul_right,mul_comm,← inner_conj_symm,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  rfl

theorem low_norm_le (x : H) : ‖e.low hc hq x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (by rw [e.low_norm_sq]; exact sub_le_self _ (Finset.sum_nonneg
    (fun _ _ => sq_nonneg _))) (norm_nonneg _)

theorem low_quad (hA : IsSelfAdjoint A) (x : H) :
    realDiagonal (e.low hc hq * A * e.low hc hq) x ≤ q * ‖x‖^2 := by
  have he : e.low hc hq * A * e.low hc hq = e.low hc hq * A := by
    rw [mul_assoc,← e.low_comm,← mul_assoc,e.low_mul]
  have hs : IsSelfAdjoint (e.low hc hq * A * e.low hc hq) :=
    hA.conjugate_self (e.low_self hc hq)
  rw [he] at hs ⊢
  let a := fun i => if e.val i ≤ q then e.val i else 0
  have hei (i : e.ι) : (e.low hc hq * A) (e.b i) = (a i:ℂ) • e.b i := by
    rw [mul_apply_eq_comp,e.eigen,map_smul,e.low_basis]
    unfold a
    split <;> simp
  refine hasSum_le ?_ (hasSum_realDiagonal_eigen e.b _ hs.isSymmetric a hei x)
    ((hilbertBasis_hasSum_norm_inner_sq e.b x).mul_left q)
  intro i
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold a
  split <;> first | assumption | exact hq.le

end TraceEigenbasis
end HighDimensionalNeumannPolya
