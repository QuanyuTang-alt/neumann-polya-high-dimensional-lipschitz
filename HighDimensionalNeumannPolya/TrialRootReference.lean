module

public import HighDimensionalNeumannPolya.TrialReferenceProduct
public import HighDimensionalNeumannPolya.TraceSymbol

/-! The projection error can be localized on both sides by the root,
even in the quadratic term of the trial numerator. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {D S : ℝ} {n m : ℕ} {A B M N P X Y : H →L[ℂ] H}

theorem TraceSymbol.root_reference (h : TraceSymbol D n S P A)
    (hn : ‖P‖ ≤ 1) (ht : TraceCap D m S (A*(P-P*P)*A)) :
    TrialReference D (max m (2*n+2)+1) S P (A*P*A) (A*A) := by
  have hp := (PowerCap.unit h.op.base zero_le_one).mono (norm_nonneg _) hn
  constructor
  · rw [← mul_assoc,← sub_mul]
    exact (h.comm.right h.op).raise (by omega)
  · have he : (P-P*P)*(A*A) =
        A*(P-P*P)*A - ((A*P-P*A) - (A*P-P*A)*P - P*(A*P-P*A))*A := by noncomm_ring
    rw [he]
    have hh := (h.comm.sub (h.comm.right hp)).sub (h.comm.left hp)
    exact (ht.sub (hh.right h.op)).raise (by omega)

def trialMain (P A X : H →L[ℂ] H) :=
  X*(A*P*A) + (A*P*A)*X - (A*P*A)*(A*P*A)

def trialSymbol (A X : H →L[ℂ] H) :=
  X*(A*A) + (A*A)*X - (A*A)*(A*A)

theorem trialMain_reference (hu : TraceSymbol D 89 S P A) (hx : TraceSymbol D 23 S P X)
    (hc : X*(A*A) = (A*A)*X) (ha : IsSelfAdjoint A) (hp : IsSelfAdjoint P)
    (hn : ‖P‖ ≤ 1) (ht : TraceCap D 200 S (A*(P-P*P)*A)) :
    TrialReference D 400 S P (trialMain P A X) (trialSymbol A X) := by
  have hP := (PowerCap.unit hu.op.base zero_le_one).mono (norm_nonneg _) hn
  have hm := hu.op.op_mul hu.op
  have hw : PowerCap D 178 1 ‖A*P*A‖ := (hu.op.op_mul hP).op_mul hu.op
  have h₁ := hu.root_reference hn ht
  have h₂ := h₁.multiply h₁ hp hn (hp.conjugate_self ha)
    (show IsSelfAdjoint (A*A) by rw [isSelfAdjoint_iff,star_mul,ha.star_eq]) hw hm
  have h₃ := h₁.left hx.op hx.comm (hm.raise (by decide)) hc
  exact ((h₃.add (h₁.right hx.op)).sub h₂).raise (by decide)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem trialSymbol_bound (hu : PowerCap D 89 1 ‖A‖) (hx : PowerCap D 23 1 ‖X‖) :
    PowerCap D 400 1 ‖trialSymbol A X‖ := by
  have hm := hu.op_mul hu
  exact (((hx.op_mul hm).op_add (hm.op_mul hx)).op_sub (hm.op_mul hm)).raise (by decide)

end HighDimensionalNeumannPolya
