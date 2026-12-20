module

public import HighDimensionalNeumannPolya.UniformTraceFactor
public import HighDimensionalNeumannPolya.UniformTraceScalars

/-! Split the identity on the numerator side as U + (1-U).
The interaction itself needs no change of basis or conjugation.
This avoids a second displacement separation after the comparison. -/

@[expose] public noncomputable section
open Set
namespace HighDimensionalNeumannPolya
variable {P H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U W M : H →L[ℂ] H) (D : P → H →L[ℂ] H)

def sideWeight (j : Bool) := if j then U else 1-U
def sideFree (j : Bool) (x : P) := if j then D x - M else D x

def sideError (p : Bool × P) :=
  sideWeight U p.1 * sideFree M D p.1 p.2 - (D p.2 - W) * sideWeight U p.1

def sideCost (u : ℝ) :=
  (u + traceNorm (W*U-U*M)) + (u + traceNorm (W*(1-U)))

theorem sideWeight_sum : ∑ j, sideWeight U j = 1 := by
  simp [sideWeight]

theorem sideWeight_bound (hu : ‖U‖ ≤ 1) (j : Bool) : ‖sideWeight U j‖ ≤ 2 := by
  cases j
  · exact (norm_sub_le (1 : H →L[ℂ] H) U).trans
      ((add_le_add ContinuousLinearMap.norm_id_le hu).trans_eq (by norm_num))
  · exact hu.trans (by norm_num)

theorem sideError_true (x : P) :
    sideError U W M D (true,x) = U*D x-D x*U + (W*U-U*M) := by
  simp only [sideError,sideWeight,sideFree,↓reduceIte,mul_sub,sub_mul]
  abel

theorem sideError_false (x : P) :
    sideError U W M D (false,x) = -(U*D x-D x*U) + W*(1-U) := by
  simp only [sideError,sideWeight,sideFree,Bool.false_eq_true,↓reduceIte,mul_sub,sub_mul,
    one_mul,mul_one]
  abel

theorem sideError_trace {s : Set P} {u : ℝ}
    (h : UniformTrace s (fun x => U*D x-D x*U) u) :
    UniformTrace (Set.univ ×ˢ s) (sideError U W M D) (sideCost U W M u) := by
  apply ((h.add (UniformTrace.const s (W*U-U*M))).split_bool
    (h.neg.add (UniformTrace.const s (W*(1-U))))).congr
  rintro ⟨j,x⟩ _
  cases j
  · exact (sideError_false U W M D x).symm
  · exact (sideError_true U W M D x).symm

end HighDimensionalNeumannPolya
