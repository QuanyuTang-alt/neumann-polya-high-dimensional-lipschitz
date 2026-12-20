module

public import HighDimensionalNeumannPolya.PowerCap
public import HighDimensionalNeumannPolya.TraceContinuity

/-! Trace ideal calculus with powers of the dimension. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {D S : ℝ} {n m : ℕ} {A B M N P X Y : H →L[ℂ] H}

def TraceCap (D : ℝ) (n : ℕ) (S : ℝ) (A : H →L[ℂ] H) : Prop :=
  PowerCap D n S (traceNorm A)

namespace TraceCap
omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem bound (h : TraceCap D n S A) : traceNorm A ≤ D^n * S := PowerCap.bound h

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem raise (h : TraceCap D n S A) (hn : n ≤ m) : TraceCap D m S A := PowerCap.raise h hn

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem of_le (hd : 2 ≤ D) (hu : traceNorm A ≤ D^n*S) : TraceCap D n S A :=
  ⟨hd,traceNorm_nonneg _,hu⟩

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem zero (hd : 2 ≤ D) (hs : 0 ≤ S) (n : ℕ) :
    TraceCap D n S (0 : H →L[ℂ] H) :=
  of_le hd (by rw [traceNorm_zero]; have : 0 < D := (by linarith); positivity)

theorem sub (h : TraceCap D n S A) (k : TraceCap D m S B) :
    TraceCap D (max n m + 1) S (A-B) :=
  (PowerCap.add h k).mono (traceNorm_nonneg _) (finiteTrace_sub _ _)

theorem add (h : TraceCap D n S A) (k : TraceCap D m S B) :
    TraceCap D (max n m + 1) S (A+B) :=
  (PowerCap.add h k).mono (traceNorm_nonneg _) (finiteTrace_add _ _)

theorem left (h : TraceCap D n S A) (k : PowerCap D m 1 ‖B‖) :
    TraceCap D (m+n) S (B*A) :=
  (k.left h).mono (traceNorm_nonneg _) (finiteTrace_left A B)

theorem right (h : TraceCap D n S A) (k : PowerCap D m 1 ‖B‖) :
    TraceCap D (m+n) S (A*B) :=
  (k.left h).mono (traceNorm_nonneg _) (finiteTrace_right A B)

theorem smul (h : TraceCap D n S A) {z : ℂ} (k : PowerCap D m 1 ‖z‖) :
    TraceCap D (m+n) S (z • A) := by
  unfold TraceCap
  rw [traceNorm_smul (isTraceClass_of_finiteDimensional_domain _)]
  exact k.left h

omit [FiniteDimensional ℂ H] in
theorem adjoint (h : TraceCap D n S A) : TraceCap D n S A.adjoint := by
  unfold TraceCap
  rw [traceNorm_adjoint]
  exact h

theorem sum {ι : Type} {s : Finset ι} {F : ι → H →L[ℂ] H} (h : PowerCap D n 1 s.card)
    (hf : ∀ i ∈ s, TraceCap D m S (F i)) (hs : 0 ≤ S) :
    TraceCap D (n+m) S (∑ i ∈ s, F i) :=
  (h.sum (f:=fun i => traceNorm (F i)) hf hs).mono (traceNorm_nonneg _) (traceNorm_finiteSum s F)

end TraceCap

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem PowerCap.op_mul (h : PowerCap D n 1 ‖A‖) (k : PowerCap D m 1 ‖B‖) :
    PowerCap D (n+m) 1 ‖A*B‖ :=
  (h.left k).mono (norm_nonneg _) (norm_mul_le _ _)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem PowerCap.op_sub (h : PowerCap D n 1 ‖A‖) (k : PowerCap D m 1 ‖B‖) :
    PowerCap D (max n m+1) 1 ‖A-B‖ :=
  (h.add k).mono (norm_nonneg _) (norm_sub_le _ _)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem PowerCap.op_add (h : PowerCap D n 1 ‖A‖) (k : PowerCap D m 1 ‖B‖) :
    PowerCap D (max n m+1) 1 ‖A+B‖ :=
  (h.add k).mono (norm_nonneg _) (norm_add_le _ _)

end HighDimensionalNeumannPolya
