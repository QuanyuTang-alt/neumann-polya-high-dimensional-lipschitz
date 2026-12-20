module

public import HighDimensionalNeumannPolya.FrequencySupported
public import HighDimensionalNeumannPolya.TraceClass

/-!
Zero extension of coefficient operators. It preserves multiplication
and the trace, and reconstructs every supported multiplier sandwich.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def frequencyLift (R : ℝ≥0)
    (A : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (coefficientInclusion R).comp (A.comp (frequencyProjection R))

theorem frequencyCompression_neg (R : ℝ≥0) (A : FreeL2 d →L[ℂ] FreeL2 d) :
    frequencyCompression R (-A) = -frequencyCompression R A := by
  simp only [frequencyCompression, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]

theorem frequencyLift_neg (R : ℝ≥0)
    (A : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R) :
    frequencyLift R (-A) = -frequencyLift R A := by
  simp only [frequencyLift, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]

theorem frequencyLift_add (R : ℝ≥0)
    (A B : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R) :
    frequencyLift R (A + B) = frequencyLift R A + frequencyLift R B := by
  simp only [frequencyLift, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

theorem frequencyLift_sub (R : ℝ≥0)
    (A B : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R) :
    frequencyLift R (A - B) = frequencyLift R A - frequencyLift R B := by
  simp only [frequencyLift, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

theorem frequencyLift_mul (R : ℝ≥0)
    (A B : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R) :
    frequencyLift R (A * B) = frequencyLift R A * frequencyLift R B := by
  apply ContinuousLinearMap.ext
  intro f
  have hPI := congrArg (fun T => T (B (frequencyProjection R f)))
    (frequencyProjection_comp_coefficientInclusion (d := d) R)
  change frequencyProjection R ((B (frequencyProjection R f)).val) =
    B (frequencyProjection R f) at hPI
  change (A (B (frequencyProjection R f))).val =
    (A (frequencyProjection R ((B (frequencyProjection R f)).val))).val
  rw [hPI]

theorem frequencyLift_isTraceClass (R : ℝ≥0)
    {A : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R}
    (hA : IsTraceClass A) : IsTraceClass (frequencyLift R A) :=
  (hA.comp_right (frequencyProjection R)).comp_left (coefficientInclusion R)

theorem frequencyLift_inner (R : ℝ≥0)
    (A : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R) (f : FreeL2 d) :
    ⟪f, frequencyLift R A f⟫_ℂ = ⟪frequencyProjection R f, A (frequencyProjection R f)⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_left (coefficientInclusion (d := d) R)
    (A (frequencyProjection R f)) f
  rw [adjoint_coefficientInclusion] at h
  exact h.symm

theorem frequencyLift_operatorTrace (R : ℝ≥0)
    {A : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R}
    (hA : IsTraceClass A) :
    operatorTrace (frequencyLift R A) = operatorTrace A := by
  rw [frequencyLift, operatorTrace_cyclic (hA.comp_right (frequencyProjection R)),
    ContinuousLinearMap.comp_assoc, frequencyProjection_comp_coefficientInclusion,
    ContinuousLinearMap.comp_id]

private theorem lift_sandwich {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (I : K →L[ℂ] H) (P : H →L[ℂ] K)
    (A : H →L[ℂ] H) (L R : K →L[ℂ] K) :
    (I.comp (L.comp P)).comp (A.comp (I.comp (R.comp P))) =
      I.comp ((L.comp ((P.comp (A.comp I)).comp R)).comp P) := by
  simp only [ContinuousLinearMap.comp_assoc]

theorem supported_sandwich_eq_frequencyLift (R : ℝ≥0)
    (l r : BoundedSymbol (Point d))
    (hl : ∀ ξ, (R : ℝ) < ‖ξ‖ → l.symbol ξ = 0)
    (hr : ∀ ξ, (R : ℝ) < ‖ξ‖ → r.symbol ξ = 0)
    (A : FreeL2 d →L[ℂ] FreeL2 d) :
    l.operator volume * A * r.operator volume =
      frequencyLift R (frequencyCompression R (l.operator volume * A * r.operator volume)) := by
  rw [mul_assoc, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    frequencyCompression_sandwich, supportedMultiplier_factorization R l hl,
    supportedMultiplier_factorization R r hr]
  exact lift_sandwich (coefficientInclusion R) (frequencyProjection R) A
    (coefficientSymbolMultiplier R l) (coefficientSymbolMultiplier R r)

theorem frequencyReconstruction_fourTerms (R : ℝ≥0)
    (A B C L : FreeL2 d →L[ℂ] FreeL2 d) :
    frequencyLift R (frequencyCompression R (A + B - C + L)) =
      frequencyLift R (frequencyCompression R A) + frequencyLift R (frequencyCompression R B) -
        frequencyLift R (frequencyCompression R C) + frequencyLift R (frequencyCompression R L) := by
  simp only [frequencyCompression_add, frequencyCompression_sub, frequencyLift_add, frequencyLift_sub]

end HighDimensionalNeumannPolya.ComplexNeumann
