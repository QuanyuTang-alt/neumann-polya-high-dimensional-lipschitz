module

public import HighDimensionalNeumannPolya.SpatialCutoffOperators
public import HighDimensionalNeumannPolya.FiniteTraceSums

/-!
The manuscript's fixed spatial-cutoff numerator Z_f on the actual
frequency L² space. Its displacement term has exactly zero trace.
The gradient correction has the exact negative q_0 trace. All
operators are self-adjoint and trace class on finite-volume domains.
Neither the active averaging parameter nor a frozen translation is
used in their definitions.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem imaginary_operator_commutator_selfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M Q : H →L[ℂ] H} (hM : IsSelfAdjoint M) (hQ : IsSelfAdjoint Q) :
    IsSelfAdjoint (Complex.I • (M * Q - Q * M)) := by
  rw [isSelfAdjoint_iff]
  simp only [star_smul, Complex.star_def, Complex.conj_I, star_sub, star_mul,
    hM.star_eq, hQ.star_eq, neg_smul, smul_sub]
  abel

theorem momentumDoubleCommutator_selfAdjoint (t : ℝ)
    {A : FreeL2 d →L[ℂ] FreeL2 d} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (momentumDoubleCommutator t A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', momentumDoubleCommutator, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (double_operator_commutator_selfAdjoint
    (shellMomentumMultiplier_selfAdjoint t i) hA).adjoint_eq

def spatialCutoffGradientOperator (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (t : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  -spatialCutoffQ0Operator hf hL +
    Complex.I • ∑ i : Fin d,
      multiplierCommutator (shellMomentumSymbol t i) (spatialCutoffQ1Operator hf hL i)

theorem spatialCutoffGradientOperator_selfAdjoint
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (t : ℝ) :
    IsSelfAdjoint (spatialCutoffGradientOperator hf hL t) := by
  have h := spatialCutoffOperators_selfAdjoint hf hL
  unfold spatialCutoffGradientOperator
  rw [Finset.smul_sum]
  exact h.2.2.1.neg.add (isSelfAdjoint_sum _ fun i _ =>
    imaginary_operator_commutator_selfAdjoint (shellMomentumMultiplier_selfAdjoint t i)
      (h.2.2.2 i))

def originalCutoffDisplacement (hf : SpatialCutoffAdmissible Ω L α f)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (originalSignedProductSymbol ε ha ht 0 0).operator volume *
    momentumDoubleCommutator (supportedMomentumShellTime (d := d) ε t)
      (spatialCutoffPositionOperator hf) *
        (originalSignedProductSymbol ε ha ht 0 0).operator volume

def originalCutoffGradientSandwich (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (originalSignedProductSymbol ε ha ht 0 0).operator volume *
    spatialCutoffGradientOperator hf hL (supportedMomentumShellTime (d := d) ε t) *
      (originalSignedProductSymbol ε ha ht 0 0).operator volume

def originalCutoffNumerator (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  threeWeightNumerator (spatialCutoffPositionOperator hf)
    ((originalSignedProductSymbol ε ha ht 0 0).operator volume)
    ((originalSignedProductSymbol ε ha ht 1 0).operator volume)
    ((originalSignedProductSymbol ε ha ht 0 1).operator volume)
    (originalCutoffDisplacement hf ε ha ht +
      (2 : ℂ) • originalCutoffGradientSandwich hf hL ε ha ht)

theorem originalCutoffDisplacement_trace_zero
    (hf : SpatialCutoffAdmissible Ω L α f)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IsTraceClass (originalCutoffDisplacement hf ε ha ht) ∧
      operatorTrace (originalCutoffDisplacement hf ε ha ht) = 0 := by
  have hk := frozenSupported_memLp (d := d) ε t (originalSignedProductSymbol ε ha ht 0 0)
    (originalSignedProductSymbol_frozenSupported ε ha ht 0 0)
  have hc := (spatialCutoffPosition_actualSandwich hf hfinite _ _ hk hk).1
  rw [originalCutoffDisplacement, momentumDoubleCommutator_sandwich]
  exact momentumDoubleCommutator_trace_zero _ hc

theorem originalCutoffDisplacement_selfAdjoint
    (hf : SpatialCutoffAdmissible Ω L α f)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IsSelfAdjoint (originalCutoffDisplacement hf ε ha ht) :=
  (momentumDoubleCommutator_selfAdjoint _ (spatialCutoffOperators_selfAdjoint hf
    (le_trans (norm_nonneg (_root_.gradient f (0 : Point d))) (hf.gradient_le _))).1).conjugate_self
      (originalSignedProductSymbol_selfAdjoint ε ha ht 0 0)

theorem originalCutoffGradientSandwich_expansion
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    originalCutoffGradientSandwich hf hL ε ha ht =
      -((originalSignedProductSymbol ε ha ht 0 0).operator volume *
        spatialCutoffQ0Operator hf hL *
          (originalSignedProductSymbol ε ha ht 0 0).operator volume) +
      Complex.I • ∑ i : Fin d,
        multiplierCommutator (shellMomentumSymbol (supportedMomentumShellTime (d := d) ε t) i)
          ((originalSignedProductSymbol ε ha ht 0 0).operator volume *
            spatialCutoffQ1Operator hf hL i *
              (originalSignedProductSymbol ε ha ht 0 0).operator volume) := by
  simp only [originalCutoffGradientSandwich, spatialCutoffGradientOperator,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  congr 1
  apply congrArg (fun A => Complex.I • A)
  simp only [← ContinuousLinearMap.mul_def, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact multiplierCommutator_sandwich _ _ _ _

theorem originalCutoffGradientSandwich_trace
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IsTraceClass (originalCutoffGradientSandwich hf hL ε ha ht) ∧
      operatorTrace (originalCutoffGradientSandwich hf hL ε ha ht) =
        -((∫ x, (spatialCutoffQ0Symbol hf hL).symbol x) *
          ∫ ξ : Point d, (originalSignedProductSymbol ε ha ht 0 0).symbol ξ *
            (originalSignedProductSymbol ε ha ht 0 0).symbol ξ) := by
  have hk := frozenSupported_memLp (d := d) ε t (originalSignedProductSymbol ε ha ht 0 0)
    (originalSignedProductSymbol_frozenSupported ε ha ht 0 0)
  have hq := spatialCutoffCoefficientSymbols_integrable hf hL hfinite
  have h₀ := integrableDensity_actualSandwich_trace_and_norm _ _ _ hq.2.1 hk hk
  have h₁ (i : Fin d) := integrableDensity_actualSandwich_trace_and_norm _ _ _
    (hq.2.2 i) hk hk
  have hc (i : Fin d) := multiplierCommutator_trace_zero
    (shellMomentumSymbol (supportedMomentumShellTime (d := d) ε t) i) (h₁ i).1
  have hs := operatorTrace_fintype_sum _ (fun i => (hc i).1)
  have hz : operatorTrace (∑ i : Fin d, multiplierCommutator
      (shellMomentumSymbol (supportedMomentumShellTime (d := d) ε t) i)
      ((originalSignedProductSymbol ε ha ht 0 0).operator volume *
        spatialCutoffQ1Operator hf hL i *
          (originalSignedProductSymbol ε ha ht 0 0).operator volume)) = 0 := by
    simp only [spatialCutoffQ1Operator]
    rw [hs.2]
    simp only [(hc _).2, Finset.sum_const_zero]
  rw [originalCutoffGradientSandwich_expansion]
  refine ⟨h₀.1.neg.add (hs.1.smul Complex.I), ?_⟩
  simp only [spatialCutoffQ0Operator, spatialCutoffQ1Operator] at hz ⊢
  rw [operatorTrace_add h₀.1.neg (hs.1.smul Complex.I),
    show operatorTrace (-( (originalSignedProductSymbol ε ha ht 0 0).operator volume *
      fourierConjugateSymbol (spatialCutoffQ0Symbol hf hL) *
        (originalSignedProductSymbol ε ha ht 0 0).operator volume)) =
      -operatorTrace ((originalSignedProductSymbol ε ha ht 0 0).operator volume *
        fourierConjugateSymbol (spatialCutoffQ0Symbol hf hL) *
          (originalSignedProductSymbol ε ha ht 0 0).operator volume)
      from by simpa only [neg_one_smul, neg_one_mul] using operatorTrace_smul h₀.1 (-1),
    operatorTrace_smul hs.1 Complex.I, hz, mul_zero, add_zero, h₀.2.1]

theorem originalCutoffGradientSandwich_selfAdjoint
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IsSelfAdjoint (originalCutoffGradientSandwich hf hL ε ha ht) :=
  (spatialCutoffGradientOperator_selfAdjoint hf hL _).conjugate_self
    (originalSignedProductSymbol_selfAdjoint ε ha ht 0 0)

theorem originalCutoffNumerator_selfAdjoint
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IsSelfAdjoint (originalCutoffNumerator hf hL ε ha ht) :=
  threeWeightNumerator_selfAdjoint (spatialCutoffOperators_selfAdjoint hf hL).1
    (originalSignedProductSymbol_selfAdjoint ε ha ht 0 0)
    (originalSignedProductSymbol_selfAdjoint ε ha ht 1 0)
    (originalSignedProductSymbol_selfAdjoint ε ha ht 0 1)
    ((originalCutoffDisplacement_selfAdjoint hf ε ha ht).add
      ((show IsSelfAdjoint (2 : ℂ) by simp).smul
        (originalCutoffGradientSandwich_selfAdjoint hf hL ε ha ht)))

theorem originalCutoffNumerator_isTraceClass
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IsTraceClass (originalCutoffNumerator hf hL ε ha ht) := by
  have hk := frozenSupported_memLp (d := d) ε t (originalSignedProductSymbol ε ha ht 0 0)
    (originalSignedProductSymbol_frozenSupported ε ha ht 0 0)
  have hx := frozenSupported_memLp (d := d) ε t (originalSignedProductSymbol ε ha ht 1 0)
    (originalSignedProductSymbol_frozenSupported ε ha ht 1 0)
  have h₁ := (spatialCutoffPosition_actualSandwich hf hfinite _ _ hx hk).1
  have h₂ := (spatialCutoffPosition_actualSandwich hf hfinite _ _ hk hx).1
  have hPK := spatialCutoffPosition_rightLocalized_isHilbertSchmidt hf hfinite _ hk
  have hKP : IsHilbertSchmidt ((originalSignedProductSymbol ε ha ht 0 0).operator volume *
      spatialCutoffPositionOperator hf) := by
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      (spatialCutoffOperators_selfAdjoint hf hL).1.adjoint_eq,
      (originalSignedProductSymbol_selfAdjoint ε ha ht 0 0).adjoint_eq] using hPK.adjoint
  have hm := hilbertSchmidt_mul_isTraceClass
    (hKP.comp_right ((originalSignedProductSymbol ε ha ht 0 1).operator volume)) hPK
  have hD := (originalCutoffDisplacement_trace_zero hf hfinite ε ha ht).1
  have hJ := (originalCutoffGradientSandwich_trace hf hL hfinite ε ha ht).1
  simpa only [originalCutoffNumerator, threeWeightNumerator, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc] using ((h₁.add h₂).sub hm).add (hD.add (hJ.smul 2))

def originalCutoffTraceNumerator (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    TraceOperator (FreeL2 d) (FreeL2 d) :=
  ⟨originalCutoffNumerator hf hL ε ha ht,
    originalCutoffNumerator_isTraceClass hf hL hfinite ε ha ht⟩

end HighDimensionalNeumannPolya
