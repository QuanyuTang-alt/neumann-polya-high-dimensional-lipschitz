module

public import HighDimensionalNeumannPolya.TraceIntegration
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Joint nuclear-norm continuity of bounded left and right factors. -/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya.TraceOperator

variable {H K L X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [CompleteSpace H] [CompleteSpace K] [CompleteSpace L]

omit [CompleteSpace H] in
theorem compLeft_boundedBilinear :
    IsBoundedBilinearMap ℂ (fun p : (K →L[ℂ] L) × TraceOperator H K => compLeft p.1 p.2) where
  add_left B B' A := ext (by
    simp only [compLeft_operator, operator_add, ContinuousLinearMap.add_comp])
  smul_left z B A := ext (by
    simp only [compLeft_operator, operator_smul, ContinuousLinearMap.smul_comp])
  add_right B A A' := (compLeft B).map_add A A'
  smul_right z B A := (compLeft B).map_smul z A
  bound := ⟨1, by norm_num, fun B A => by
    simpa only [one_mul, norm_def, compLeft_operator] using
      traceNorm_comp_left_le A.traceClass B⟩

theorem compRight_boundedBilinear :
    IsBoundedBilinearMap ℂ (fun p : (L →L[ℂ] H) × TraceOperator H K => compRight p.1 p.2) where
  add_left B B' A := ext (by
    simp only [compRight_operator, operator_add, ContinuousLinearMap.comp_add])
  smul_left z B A := ext (by
    simp only [compRight_operator, operator_smul, ContinuousLinearMap.comp_smul])
  add_right B A A' := (compRight B).map_add A A'
  smul_right z B A := (compRight B).map_smul z A
  bound := ⟨1, by norm_num, fun B A => by
    simpa only [one_mul, norm_def, compRight_operator] using
      traceNorm_comp_right_le A.traceClass B⟩

variable [TopologicalSpace X]

omit [CompleteSpace H] in
theorem continuous_compLeft {A : X → TraceOperator H K} {B : X → K →L[ℂ] L}
    (hB : Continuous B) (hA : Continuous A) :
    Continuous (fun x => compLeft (B x) (A x)) :=
  compLeft_boundedBilinear.continuous.comp (hB.prodMk hA)

theorem continuous_compRight {A : X → TraceOperator H K} {B : X → L →L[ℂ] H}
    (hB : Continuous B) (hA : Continuous A) :
    Continuous (fun x => compRight (B x) (A x)) :=
  compRight_boundedBilinear.continuous.comp (hB.prodMk hA)

end HighDimensionalNeumannPolya.TraceOperator
