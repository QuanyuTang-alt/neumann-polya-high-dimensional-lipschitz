module

public import HighDimensionalNeumannPolya.TraceDifferentiation

/-!
Complex differentiation of bounded multipliers around a fixed trace-class
operator, in the nuclear Banach space and after taking the trace.
The same multiplier may appear on both sides without conjugation.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya.TraceOperator

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [CompleteSpace H] [CompleteSpace K] [CompleteSpace L]

omit [CompleteSpace H] in
theorem hasComplexDerivAt_compLeft {A : ℂ → TraceOperator H K}
    {B : ℂ → K →L[ℂ] L} {A' : TraceOperator H K} {B' : K →L[ℂ] L} {z : ℂ}
    (hB : HasDerivAt B B' z) (hA : HasDerivAt A A' z) :
    HasDerivAt (fun w => compLeft (B w) (A w))
      (compLeft (B z) A' + compLeft B' (A z)) z :=
  (compLeft_boundedBilinear (H := H) (K := K) (L := L)).toContinuousLinearMap
    |>.hasDerivAt_of_bilinear (fun _ => hB) (fun _ => hA)

theorem hasComplexDerivAt_compRight {A : ℂ → TraceOperator H K}
    {B : ℂ → L →L[ℂ] H} {A' : TraceOperator H K} {B' : L →L[ℂ] H} {z : ℂ}
    (hB : HasDerivAt B B' z) (hA : HasDerivAt A A' z) :
    HasDerivAt (fun w => compRight (B w) (A w))
      (compRight (B z) A' + compRight B' (A z)) z :=
  (compRight_boundedBilinear (H := H) (K := K) (L := L)).toContinuousLinearMap
    |>.hasDerivAt_of_bilinear (fun _ => hB) (fun _ => hA)

theorem hasComplexDerivAt_trace {A : ℂ → TraceOperator H H}
    {A' : TraceOperator H H} {z : ℂ} (hA : HasDerivAt A A' z) :
    HasDerivAt (fun w => operatorTrace (A w).operator) (operatorTrace A'.operator) z :=
  (trace (H := H)).hasFDerivAt.comp_hasDerivAt z hA

theorem hasComplexDerivAt_localizedSandwich (Q : TraceOperator H H)
    {l r : ℂ → H →L[ℂ] H} {l' r' : H →L[ℂ] H} {z : ℂ}
    (hl : HasDerivAt l l' z) (hr : HasDerivAt r r' z) :
    HasDerivAt (fun w => localizedSandwich Q (l w) (r w))
      (localizedSandwich Q l' (r z) + localizedSandwich Q (l z) r') z := by
  have hleft := hasComplexDerivAt_compLeft hl (hasDerivAt_const z Q)
  simp only [compLeft, map_zero, zero_add] at hleft
  exact hasComplexDerivAt_compRight hr hleft

theorem hasComplexDerivAt_localizedSandwich_trace (Q : TraceOperator H H)
    {l r : ℂ → H →L[ℂ] H} {l' r' : H →L[ℂ] H} {z : ℂ}
    (hl : HasDerivAt l l' z) (hr : HasDerivAt r r' z) :
    HasDerivAt (fun w => operatorTrace (l w * Q.operator * r w))
      (operatorTrace (l' * Q.operator * r z) + operatorTrace (l z * Q.operator * r')) z := by
  have h := hasComplexDerivAt_trace (hasComplexDerivAt_localizedSandwich Q hl hr)
  have ht := operatorTrace_add (localizedSandwich Q l' (r z)).traceClass
    (localizedSandwich Q (l z) r').traceClass
  change operatorTrace (l' * Q.operator * r z + l z * Q.operator * r') =
    operatorTrace (l' * Q.operator * r z) + operatorTrace (l z * Q.operator * r') at ht
  simpa only [operator_add, localizedSandwich_operator, ht] using h

theorem differentiableOn_localizedSandwich (Q : TraceOperator H H)
    {s : Set ℂ} {l r : ℂ → H →L[ℂ] H}
    (hl : DifferentiableOn ℂ l s) (hr : DifferentiableOn ℂ r s) :
    DifferentiableOn ℂ (fun w => localizedSandwich Q (l w) (r w)) s := by
  intro z hz
  have hleft := (fixedCompLeft Q).hasFDerivAt.comp_hasDerivWithinAt z
    (hl z hz).hasDerivWithinAt
  exact ((compRight_boundedBilinear (H := H) (K := H) (L := H)).toContinuousLinearMap
    |>.hasDerivWithinAt_of_bilinear (hr z hz).hasDerivWithinAt
      hleft).differentiableWithinAt

end HighDimensionalNeumannPolya.TraceOperator
