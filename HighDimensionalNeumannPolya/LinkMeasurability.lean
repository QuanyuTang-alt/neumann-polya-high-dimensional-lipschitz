module

public import HighDimensionalNeumannPolya.AppendedLink
public import HighDimensionalNeumannPolya.IntegratedDoubleCut

/-! Integrability of capped links under finite parameter laws, including
at singular values of the matrix pencils. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya

variable {P : Type*} [MeasurableSpace P] {H G K J : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ G]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]
  {A : P → H →L[ℂ] H} {B : P → G →L[ℂ] G} {μ : Measure P} [IsFiniteMeasure μ]

omit [CompleteSpace J] [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [FiniteDimensional ℂ J] in
theorem measurable_inverseLink (ha : Measurable A) (hb : Measurable B) (C : K →L[ℂ] H)
    (E : G →L[ℂ] H) (R : J →L[ℂ] G) :
    Measurable (fun p => inverseLink (A p) (B p) C E R) :=
  (show Continuous (fun W : (H →L[ℂ] H) × (G →L[ℂ] G) =>
    C.adjoint.comp (W.1.comp (E.comp (W.2.comp R)))) by fun_prop).measurable.comp
    ((measurable_banach_ringInverse.comp ha).prodMk (measurable_banach_ringInverse.comp hb))

theorem integrable_cap {X : P → J →L[ℂ] K} (hx : Measurable X) :
    Integrable (fun p => capNorm (X p)) μ :=
  (integrable_const (Module.finrank ℂ K : ℝ)).mono'
    (capNorm_continuous.measurable.comp hx).aestronglyMeasurable
    (Eventually.of_forall fun _ => by rw [Real.norm_of_nonneg (capNorm_nonneg _)]; exact capNorm_le_dim _)

omit [FiniteDimensional ℂ H] in
theorem integrable_inverseLink (ha : Measurable A) (hb : Measurable B)
    (C : K →L[ℂ] H) (E : G →L[ℂ] H) (R : J →L[ℂ] G) :
    Integrable (fun p => capNorm (inverseLink (A p) (B p) C E R)) μ :=
  integrable_cap (measurable_inverseLink ha hb C E R)

omit [FiniteDimensional ℂ H] in
theorem integral_appended_cap_bound (μ : Measure P) [IsFiniteMeasure μ]
    (ha : Measurable A) (hb : Measurable B) (C : K →L[ℂ] H) (R : J →L[ℂ] G)
    (E : G →L[ℂ] H) :
    (∫ p, capNorm (inverseLink (A p) (B p) C E R) ∂μ) ≤
      ∫ p, capNorm ((compressedResolvent (A p)
        (finiteAppendColumns C (polarSquareFirstColumn E))).comp
          ((matchColumns K J G).comp (compressedResolvent (B p)
            (finiteAppendColumns R (polarSquareSecondColumn E))))) ∂μ :=
  integral_mono (integrable_inverseLink ha hb C E R)
    (integrable_cap (measurable_link (measurable_compressedResolvent ha _)
      (measurable_compressedResolvent hb _) _)) (fun _ => appended_cap_bound _ _ _ _ _)

end HighDimensionalNeumannPolya
