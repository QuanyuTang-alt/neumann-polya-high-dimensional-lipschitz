module

public import HighDimensionalNeumannPolya.TraceTransition
public import HighDimensionalNeumannPolya.GridRootComm

/-! Real affine functions, smooth transitions and positive roots. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}
namespace TraceSymbol
variable {D S a c : ℝ} {n : ℕ} {x : ι → ℝ}

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem scale_nonneg (h : TraceSymbol D n S A B) : 0 ≤ S := PowerCap.scale h.comm

theorem times_const (h : TraceSymbol D n S A (basisDiag b x)) (ha : |a| ≤ D) :
    TraceSymbol D (n+2) S A (basisDiag b (fun i => a * x i)) := by
  exact ((const b h.scale_nonneg (PowerCap.of_le h.op.base (abs_nonneg _) ha)).times h).raise
    (by omega)

theorem minus_const (h : TraceSymbol D n S A (basisDiag b x)) (ha : |a| ≤ D) :
    TraceSymbol D (n+2) S A (basisDiag b (fun i => x i - a)) := by
  rw [← basisDiag_sub]
  exact (h.sub (const b h.scale_nonneg (PowerCap.of_le h.op.base (abs_nonneg _) ha))).raise
    (by omega)

theorem step (h : TraceSymbol D n S A (basisDiag b x)) (hd : transitionFourierCost ≤ D)
    (ha : |a| ≤ D) (hc : |c| ≤ D) :
    TraceSymbol D (n+5) S A (basisDiag b (fun i => Real.smoothTransition (a*x i-c))) :=
  ((h.times_const ha).minus_const hc).transition hd

theorem sqrt (h : TraceSymbol D n S A (basisDiag b x)) (hc : 0 < c)
    (hd : (Real.sqrt c)⁻¹ ≤ D) (hx : ∀ i, c ≤ x i) :
    TraceSymbol D (n+1) S A (basisDiag b (fun i => Real.sqrt (x i))) := by
  have hp := h.op.pos
  have hb (i : ι) : Real.sqrt (x i) ≤ D^n := by
    have hk := (le_abs_self _).trans ((basisDiag_le_norm b x i).trans h.op.bound)
    rw [mul_one] at hk
    exact (Real.sqrt_le_left (by positivity)).mpr (hk.trans (le_self_pow₀
      (one_le_pow₀ h.op.one_le) (by decide)))
  have ht := gridBracket_root (b:=b) (A:=A) (x:=fun i => Real.sqrt (x i))
    (Real.sqrt_pos_of_pos hc) (le_max_left _ (D^n)) (fun i => Real.sqrt_le_sqrt (hx i))
    (fun i => (hb i).trans (le_max_right _ _))
  simp only [Real.sq_sqrt (hc.le.trans (hx _))] at ht
  refine ⟨?_,((PowerCap.of_le h.op.base (by positivity) hd).left h.comm |>.mono
    (traceNorm_nonneg _) ht).raise (by omega)⟩
  apply PowerCap.raise (n:=n) _ (Nat.le_succ _)
  refine (PowerCap.val h.op.base n).mono (norm_nonneg _) (basisDiag_norm b (by positivity) ?_)
  exact fun i => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hb i

end TraceSymbol
end HighDimensionalNeumannPolya
