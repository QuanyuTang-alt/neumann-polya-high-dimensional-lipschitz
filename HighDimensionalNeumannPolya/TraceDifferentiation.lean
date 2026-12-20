module

public import HighDimensionalNeumannPolya.TraceBilinear
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Differentiation in the nuclear Banach space, followed by its bounded
trace functional. A fixed trace-class localization admits bounded
operator curves on both sides.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya.TraceOperator

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [CompleteSpace H] [CompleteSpace K] [CompleteSpace L]

omit [CompleteSpace H] in
theorem hasDerivAt_compLeft {A : ℝ → TraceOperator H K} {B : ℝ → K →L[ℂ] L}
    {A' : TraceOperator H K} {B' : K →L[ℂ] L} {t : ℝ}
    (hB : HasDerivAt B B' t) (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => compLeft (B s) (A s))
      (compLeft (B t) A' + compLeft B' (A t)) t := by
  exact (compLeft_boundedBilinear (H := H) (K := K) (L := L)).toContinuousLinearMap
    |>.bilinearRestrictScalars ℝ
    |>.hasDerivAt_of_bilinear (fun _ => hB) (fun _ => hA)

theorem hasDerivAt_compRight {A : ℝ → TraceOperator H K} {B : ℝ → L →L[ℂ] H}
    {A' : TraceOperator H K} {B' : L →L[ℂ] H} {t : ℝ}
    (hB : HasDerivAt B B' t) (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => compRight (B s) (A s))
      (compRight (B t) A' + compRight B' (A t)) t := by
  exact (compRight_boundedBilinear (H := H) (K := K) (L := L)).toContinuousLinearMap
    |>.bilinearRestrictScalars ℝ
    |>.hasDerivAt_of_bilinear (fun _ => hB) (fun _ => hA)

theorem hasDerivAt_trace {A : ℝ → TraceOperator H H} {A' : TraceOperator H H} {t : ℝ}
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => operatorTrace (A s).operator) (operatorTrace A'.operator) t :=
  ((trace (H := H)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hA

def localizedSandwich (Q : TraceOperator H H) (l r : H →L[ℂ] H) : TraceOperator H H :=
  compRight r (compLeft l Q)

@[simp] theorem localizedSandwich_operator (Q : TraceOperator H H) (l r : H →L[ℂ] H) :
    (localizedSandwich Q l r).operator = l * Q.operator * r := rfl

theorem hasDerivAt_localizedSandwich (Q : TraceOperator H H)
    {l r : ℝ → H →L[ℂ] H} {l' r' : H →L[ℂ] H} {t : ℝ}
    (hl : HasDerivAt l l' t) (hr : HasDerivAt r r' t) :
    HasDerivAt (fun s => localizedSandwich Q (l s) (r s))
      (localizedSandwich Q l' (r t) + localizedSandwich Q (l t) r') t := by
  have hleft := hasDerivAt_compLeft hl (hasDerivAt_const t Q)
  simp only [compLeft, map_zero, zero_add] at hleft
  exact hasDerivAt_compRight hr hleft

theorem hasDerivAt_localizedSandwich_trace (Q : TraceOperator H H)
    {l r : ℝ → H →L[ℂ] H} {l' r' : H →L[ℂ] H} {t : ℝ}
    (hl : HasDerivAt l l' t) (hr : HasDerivAt r r' t) :
    HasDerivAt (fun s => operatorTrace (l s * Q.operator * r s))
      (operatorTrace (l' * Q.operator * r t) + operatorTrace (l t * Q.operator * r')) t := by
  have h := hasDerivAt_trace (hasDerivAt_localizedSandwich Q hl hr)
  have ht := operatorTrace_add (localizedSandwich Q l' (r t)).traceClass
    (localizedSandwich Q (l t) r').traceClass
  change operatorTrace (l' * Q.operator * r t + l t * Q.operator * r') =
    operatorTrace (l' * Q.operator * r t) + operatorTrace (l t * Q.operator * r') at ht
  simpa only [operator_add, localizedSandwich_operator, ht] using h

end HighDimensionalNeumannPolya.TraceOperator
