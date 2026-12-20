module

public import HighDimensionalNeumannPolya.TraceCap
public import HighDimensionalNeumannPolya.TwoReferences

/-! A reference need only be almost idempotent on the support of
the trial. In particular no unweighted projection error is assumed. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {D S : ℝ} {n m : ℕ} {A B M N P X Y : H →L[ℂ] H}

structure TrialReference (D : ℝ) (n : ℕ) (S : ℝ) (P A M : H →L[ℂ] H) : Prop where
  fit : TraceCap D n S (A-P*M)
  loss : TraceCap D n S ((P-P*P)*M)

namespace TrialReference
omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem raise (h : TrialReference D n S P A M) (hn : n ≤ m) :
    TrialReference D m S P A M := ⟨h.fit.raise hn,h.loss.raise hn⟩

theorem add (h : TrialReference D n S P A M) (k : TrialReference D m S P B N) :
    TrialReference D (max n m + 1) S P (A+B) (M+N) := by
  constructor
  · rw [mul_add,add_sub_add_comm]
    exact h.fit.add k.fit
  · rw [mul_add]
    exact h.loss.add k.loss

theorem sub (h : TrialReference D n S P A M) (k : TrialReference D m S P B N) :
    TrialReference D (max n m + 1) S P (A-B) (M-N) := by
  constructor
  · rw [mul_sub,sub_sub_sub_comm]
    exact h.fit.sub k.fit
  · rw [mul_sub]
    exact h.loss.sub k.loss

theorem right (h : TrialReference D n S P A M) (hx : PowerCap D m 1 ‖X‖) :
    TrialReference D (m+n) S P (A*X) (M*X) := by
  constructor
  · rw [← mul_assoc,← sub_mul]
    exact h.fit.right hx
  · rw [← mul_assoc]
    exact h.loss.right hx

theorem left (h : TrialReference D n S P A M) (hx : PowerCap D m 1 ‖X‖)
    (hc : TraceCap D m S (X*P-P*X)) (hm : PowerCap D n 1 ‖M‖) (he : X*M=M*X) :
    TrialReference D (m+n+1) S P (X*A) (X*M) := by
  constructor
  · rw [show X*A-P*(X*M) = X*(A-P*M)+(X*P-P*X)*M by noncomm_ring]
    have ht := h.fit.left hx
    have hs := hc.right hm
    rw [Nat.add_comm n m] at hs
    simpa only [max_self] using ht.add hs
  · rw [he,← mul_assoc]
    exact (h.loss.right hx).raise (Nat.le_succ _)

theorem perturb (h : TrialReference D n S P A M) (hb : TraceCap D m S B) :
    TrialReference D (max n m + 1) S P (A+B) M := by
  refine ⟨?_,h.loss.raise (by omega)⟩
  rw [add_sub_right_comm]
  exact h.fit.add hb

theorem sum {ι : Type} {s : Finset ι} {U V : ι → H →L[ℂ] H}
    (h : PowerCap D n 1 s.card) (hs : 0 ≤ S)
    (hf : ∀ i ∈ s, TrialReference D m S P (U i) (V i)) :
    TrialReference D (n+m) S P (∑ i ∈ s, U i) (∑ i ∈ s, V i) := by
  constructor
  · rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact TraceCap.sum h (fun i hi => (hf i hi).fit) hs
  · rw [Finset.mul_sum]
    exact TraceCap.sum h (fun i hi => (hf i hi).loss) hs

end TrialReference
end HighDimensionalNeumannPolya
