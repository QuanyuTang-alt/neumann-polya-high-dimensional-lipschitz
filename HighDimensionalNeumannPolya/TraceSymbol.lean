module

public import HighDimensionalNeumannPolya.TraceCap
public import HighDimensionalNeumannPolya.GridRotationBlocks

/-! Algebra for operators with trace-controlled commutators. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {D S : ℝ} {n m : ℕ} {A B M N P X Y : H →L[ℂ] H}

structure TraceSymbol (D : ℝ) (n : ℕ) (S : ℝ) (P A : H →L[ℂ] H) : Prop where
  op : PowerCap D n 1 ‖A‖
  comm : TraceCap D n S (A*P-P*A)

namespace TraceSymbol
omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem raise (h : TraceSymbol D n S P A) (hn : n ≤ m) :
    TraceSymbol D m S P A := ⟨h.op.raise hn,h.comm.raise hn⟩

theorem add (h : TraceSymbol D n S P A) (k : TraceSymbol D m S P B) :
    TraceSymbol D (max n m+1) S P (A+B) := by
  refine ⟨h.op.op_add k.op,?_⟩
  rw [add_mul,mul_add,add_sub_add_comm]
  exact h.comm.add k.comm

theorem sub (h : TraceSymbol D n S P A) (k : TraceSymbol D m S P B) :
    TraceSymbol D (max n m+1) S P (A-B) := by
  refine ⟨h.op.op_sub k.op,?_⟩
  rw [sub_mul,mul_sub,sub_sub_sub_comm]
  exact h.comm.sub k.comm

theorem mul (h : TraceSymbol D n S P A) (k : TraceSymbol D m S P B) :
    TraceSymbol D (n+m+1) S P (A*B) := by
  refine ⟨(h.op.op_mul k.op).raise (Nat.le_succ _),?_⟩
  rw [show A*B*P-P*(A*B) = A*(B*P-P*B)+(A*P-P*A)*B by noncomm_ring]
  exact ((k.comm.left h.op).add (h.comm.right k.op)).raise (by omega)

theorem sum {ι : Type} {s : Finset ι} {U : ι → H →L[ℂ] H}
    (h : PowerCap D n 1 s.card) (hs : 0 ≤ S)
    (hf : ∀ i ∈ s, TraceSymbol D m S P (U i)) :
    TraceSymbol D (n+m) S P (∑ i ∈ s, U i) := by
  constructor
  · exact (h.sum (f:=fun i => ‖U i‖) (fun i hi => (hf i hi).op)
      zero_le_one).mono (norm_nonneg _) (norm_sum_le _ _)
  · rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact TraceCap.sum h (fun i hi => (hf i hi).comm) hs

variable {ι : Type} [Fintype ι] {b : OrthonormalBasis ι ℂ H} {x y : ι → ℝ}
omit [FiniteDimensional ℂ H] in
theorem const (b : OrthonormalBasis ι ℂ H) (hs : 0 ≤ S) {t : ℝ} (h : PowerCap D n 1 |t|) :
    TraceSymbol D n S P (basisDiag b (fun _ => t)) := by
  refine ⟨h.mono (norm_nonneg _) (basisDiag_norm b (abs_nonneg _) fun _ => le_rfl),?_⟩
  have he : basisDiag b (fun _ => t)*P-P*basisDiag b (fun _ => t) = 0 := by
    rw [sub_eq_zero]
    apply gridEntry_ext b
    intro i j
    rw [gridEntry_left,gridEntry_right]
  rw [he]
  exact TraceCap.zero h.base hs _

theorem times (h : TraceSymbol D n S P (basisDiag b x)) (k : TraceSymbol D m S P (basisDiag b y)) :
    TraceSymbol D (n+m+1) S P (basisDiag b (fun i => x i * y i)) := by
  rw [← basisDiag_mul]
  exact h.mul k

end TraceSymbol
end HighDimensionalNeumannPolya
