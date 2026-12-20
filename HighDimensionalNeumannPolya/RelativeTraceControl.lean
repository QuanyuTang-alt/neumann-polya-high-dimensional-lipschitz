module

public import HighDimensionalNeumannPolya.SmoothRelativeCornerTrace

/-!
Finite sums of actual trace-class comparisons. The comparison object is
retained until the final algebraic identity, so that trace linearity is
only used for operators already proved trace class.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def RelativeTraceControl (X Y : H →L[ℂ] H) (K : ℝ) : Prop :=
  IsTraceClass X ∧ IsTraceClass Y ∧ ‖operatorTrace X - operatorTrace Y‖ ≤ K

namespace RelativeTraceControl

theorem add {X Y U V : H →L[ℂ] H} {K L : ℝ}
    (h : RelativeTraceControl X Y K) (g : RelativeTraceControl U V L) :
    RelativeTraceControl (X + U) (Y + V) (K + L) := by
  refine ⟨h.1.add g.1, h.2.1.add g.2.1, ?_⟩
  rw [operatorTrace_add h.1 g.1, operatorTrace_add h.2.1 g.2.1]
  rw [show (operatorTrace X + operatorTrace U) - (operatorTrace Y + operatorTrace V) =
    (operatorTrace X - operatorTrace Y) + (operatorTrace U - operatorTrace V) by abel]
  exact (norm_add_le _ _).trans (add_le_add h.2.2 g.2.2)

theorem sub {X Y U V : H →L[ℂ] H} {K L : ℝ}
    (h : RelativeTraceControl X Y K) (g : RelativeTraceControl U V L) :
    RelativeTraceControl (X - U) (Y - V) (K + L) := by
  refine ⟨h.1.sub g.1, h.2.1.sub g.2.1, ?_⟩
  rw [operatorTrace_sub_traceClass h.1 g.1, operatorTrace_sub_traceClass h.2.1 g.2.1]
  rw [show (operatorTrace X - operatorTrace U) - (operatorTrace Y - operatorTrace V) =
    (operatorTrace X - operatorTrace Y) - (operatorTrace U - operatorTrace V) by abel]
  exact (norm_sub_le _ _).trans (add_le_add h.2.2 g.2.2)

theorem difference {X Y : H →L[ℂ] H} {K : ℝ} (h : RelativeTraceControl X Y K) :
    IsTraceClass (X - Y) ∧ ‖operatorTrace (X - Y)‖ ≤ K := by
  refine ⟨h.1.sub h.2.1, ?_⟩
  rw [operatorTrace_sub_traceClass h.1 h.2.1]
  exact h.2.2

theorem difference_add_two {X Y U V : H →L[ℂ] H} {K L M : ℝ}
    (h : RelativeTraceControl X Y K)
    (hU : IsTraceClass U) (hnU : ‖operatorTrace U‖ ≤ L)
    (hV : IsTraceClass V) (hnV : ‖operatorTrace V‖ ≤ M) :
    IsTraceClass (X - Y + U + V) ∧
      ‖operatorTrace (X - Y + U + V)‖ ≤ K + L + M := by
  have hd := h.difference
  refine ⟨(hd.1.add hU).add hV, ?_⟩
  rw [operatorTrace_add (hd.1.add hU) hV, operatorTrace_add hd.1 hU]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hd.2 hnU) hnV)

end RelativeTraceControl

end HighDimensionalNeumannPolya
