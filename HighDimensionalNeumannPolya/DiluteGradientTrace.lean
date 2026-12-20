module

public import HighDimensionalNeumannPolya.DiluteDouble

/-! The only gradient contribution to the trace is the negative
square of the spatial derivative. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {D : ℝ}
namespace Dilute
variable {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
  (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)

set_option maxHeartbeats 800000

theorem gradient_expansion
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (D : ℝ) :
    gradientTerm D hf hL =
      -((mask d D).operator volume *
        spatialCutoffQ0Operator hf hL *
          (mask d D).operator volume) +
      Complex.I • ∑ i : Fin d,
        multiplierCommutator (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 0) i)
          ((mask d D).operator volume *
            spatialCutoffQ1Operator hf hL i *
              (mask d D).operator volume) := by
  simp only [gradientTerm, time, spatialCutoffGradientOperator,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  congr 1
  apply congrArg (fun A => Complex.I • A)
  simp only [← ContinuousLinearMap.mul_def, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact multiplierCommutator_sandwich _ _ _ _

theorem gradient_trace
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hD : 0 ≤ D) :
    IsTraceClass (gradientTerm D hf hL) ∧
      operatorTrace (gradientTerm D hf hL) =
        -((∫ x, (spatialCutoffQ0Symbol hf hL).symbol x) *
          ∫ ξ : Point d, (mask d D).symbol ξ *
            (mask d D).symbol ξ) := by
  have hk := mask_mem d hD
  have hq := spatialCutoffCoefficientSymbols_integrable hf hL hfinite
  have h₀ := integrableDensity_actualSandwich_trace_and_norm _ _ _ hq.2.1 hk hk
  have h₁ (i : Fin d) := integrableDensity_actualSandwich_trace_and_norm _ _ _
    (hq.2.2 i) hk hk
  have hc (i : Fin d) := multiplierCommutator_trace_zero
    (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 0) i) (h₁ i).1
  have hs := operatorTrace_fintype_sum _ (fun i => (hc i).1)
  have hz : operatorTrace (∑ i : Fin d, multiplierCommutator
      (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 0) i)
      ((mask d D).operator volume *
        spatialCutoffQ1Operator hf hL i *
          (mask d D).operator volume)) = 0 := by
    simp only [spatialCutoffQ1Operator]
    rw [hs.2]
    simp only [(hc _).2, Finset.sum_const_zero]
  rw [gradient_expansion]
  refine ⟨h₀.1.neg.add (hs.1.smul Complex.I), ?_⟩
  simp only [spatialCutoffQ0Operator, spatialCutoffQ1Operator] at hz ⊢
  rw [operatorTrace_add h₀.1.neg (hs.1.smul Complex.I),
    show operatorTrace (-( (mask d D).operator volume *
      fourierConjugateSymbol (spatialCutoffQ0Symbol hf hL) *
        (mask d D).operator volume)) =
      -operatorTrace ((mask d D).operator volume *
        fourierConjugateSymbol (spatialCutoffQ0Symbol hf hL) *
          (mask d D).operator volume)
      from by simpa only [neg_one_smul, neg_one_mul] using operatorTrace_smul h₀.1 (-1),
    operatorTrace_smul hs.1 Complex.I, hz, mul_zero, add_zero, h₀.2.1]

end Dilute
end HighDimensionalNeumannPolya
