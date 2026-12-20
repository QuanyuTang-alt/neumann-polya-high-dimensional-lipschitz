module

public import HighDimensionalNeumannPolya.AppendedCompression

/-! A free reference for one part of a row. This uses the intertwining
error B M - A B directly, so the second part may have the unperturbed
positive diagonal. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

variable {P H G W K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

structure DiagonalChannel (P H G W : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] where
  M : P → G →L[ℂ] G
  F : G →L[ℂ] G
  B : G →L[ℂ] H
  X : W →L[ℂ] H
  Y : W →L[ℂ] G
  V : P → W →L[ℂ] W

namespace DiagonalChannel
variable (D : DiagonalChannel P H G W) (A : P → H →L[ℂ] H) (C : K →L[ℂ] H)

def exactAt (p : P) : Prop :=
  D.B.comp (D.M p) - (A p).comp D.B = D.X.comp ((D.V p).comp D.Y.adjoint)

def columns := finiteAppendColumns (D.B.adjoint.comp C) D.Y

def outside (p : P) : HilbertPair K W →L[ℂ] K :=
  WithLp.fstL 2 ℂ K W + (inverseBlock (A p) C D.X).comp
    ((D.V p).comp (WithLp.sndL 2 ℂ K W))

def reference (p : P) : G →L[ℂ] K :=
  (D.outside A C p).comp ((D.columns C).adjoint.comp (Ring.inverse (D.M p)))

theorem outside_columns (p : P) :
    (D.outside A C p).comp (D.columns C).adjoint =
      C.adjoint.comp D.B +
        (inverseBlock (A p) C D.X).comp ((D.V p).comp D.Y.adjoint) := by
  ext x
  simp only [outside, columns, ContinuousLinearMap.comp_apply,add_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, finiteAppendColumns_adjoint_fst,
    finiteAppendColumns_adjoint_snd,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem reference_eq {p : P} (ha : IsUnit (A p)) (hm : IsUnit (D.M p))
    (he : D.exactAt A p) : D.reference A C p = inverseBlock (A p) C D.B := by
  have hu (x : H) : Ring.inverse (A p) (A p x) = x :=
    congrArg (fun T : H →L[ℂ] H => T x) (Ring.inverse_mul_cancel _ ha)
  have hv (x : G) : D.M p (Ring.inverse (D.M p) x) = x :=
    congrArg (fun T : G →L[ℂ] G => T x) (Ring.mul_inverse_cancel _ hm)
  have hh (x : G) : D.X (D.V p (D.Y.adjoint x)) = D.B (D.M p x) - A p (D.B x) :=
    congrArg (fun T : G →L[ℂ] H => T x) (Eq.symm he)
  rw [reference,← ContinuousLinearMap.comp_assoc,D.outside_columns]
  ext x
  simp only [ContinuousLinearMap.comp_apply, add_apply, inverseBlock, hh, hv, map_sub, hu]
  abel

theorem column_cost [FiniteDimensional ℂ K] [FiniteDimensional ℂ W] (v : ℝ)
    (hv : ‖D.B‖ ≤ v) :
    hilbertSchmidtNorm (D.columns C)^2 ≤
      v^2 * hilbertSchmidtNorm C^2 + hilbertSchmidtNorm D.Y^2 := by
  rw [columns,append_hs]
  apply add_le_add_left
  have h := hilbertSchmidtNorm_comp_left_le (isHilbertSchmidt_of_finiteDimensional_domain C)
    D.B.adjoint
  rw [ContinuousLinearMap.adjoint.norm_map] at h
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _)
    (h.trans (mul_le_mul_of_nonneg_right hv (hilbertSchmidtNorm_nonneg _))) _

end DiagonalChannel
end HighDimensionalNeumannPolya
