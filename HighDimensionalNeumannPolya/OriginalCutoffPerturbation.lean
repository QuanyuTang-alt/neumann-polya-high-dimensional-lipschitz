module

public import HighDimensionalNeumannPolya.SpatialDensitySquareKernel

/-!
The literal spatial cutoff perturbation before inverse-denominator
conjugation. U is the squared-displacement change and Y is the rest.
Its kernel, zero trace, nuclearity, self-adjointness and the complete
five-term quadratic expansion are proved for the actual coefficients.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem momentumDoubleCommutator_sub (t : ℝ) (A B : FreeL2 d →L[ℂ] FreeL2 d) :
    momentumDoubleCommutator t (A - B) =
      momentumDoubleCommutator t A - momentumDoubleCommutator t B := by
  unfold momentumDoubleCommutator
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [multiplierCommutator, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
  abel

theorem threeWeight_cutoff_decomposition {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P E U V K D₀ D₁ J : H →L[ℂ] H) :
    threeWeightNumerator (P + E) U V K (D₁ + J) -
      threeWeightNumerator P U V K D₀ - (D₁ - D₀) =
        V * E * U + U * E * V -
          U * E * K * P * U - U * P * K * E * U -
            U * E * K * E * U + J := by
  simp only [threeWeightNumerator]
  noncomm_ring

def originalCutoffDisplacementChange (hf : SpatialCutoffAdmissible Ω L α f)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  spatialDensitySquareSandwich (spatialCutoffErrorSymbol hf) ε t
    (originalSignedProductSymbol ε ha ht 0 0) (originalSignedProductSymbol ε ha ht 0 0)

def originalCutoffOrdinaryChange (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  originalCutoffNumerator hf hL ε ha ht - originalSignedNumerator Ω ε ha ht -
    originalCutoffDisplacementChange hf ε ha ht

theorem originalCutoffDisplacementChange_eq_difference
    (hf : SpatialCutoffAdmissible Ω L α f)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    originalCutoffDisplacementChange hf ε ha ht =
      originalCutoffDisplacement hf ε ha ht - originalSignedDisplacement Ω ε ha ht := by
  change (originalSignedProductSymbol ε ha ht 0 0).operator volume *
    momentumDoubleCommutator _ (spatialCutoffErrorOperator hf) *
      (originalSignedProductSymbol ε ha ht 0 0).operator volume = _
  rw [spatialCutoffErrorOperator_eq_difference, momentumDoubleCommutator_sub]
  simp only [mul_sub, sub_mul, originalCutoffDisplacement, originalSignedDisplacement,
    shellDoubleCommutator, momentumDoubleCommutator]

theorem originalCutoffDisplacementChange_trace_zero
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IsTraceClass (originalCutoffDisplacementChange hf ε ha ht) ∧
      operatorTrace (originalCutoffDisplacementChange hf ε ha ht) = 0 := by
  have hk := frozenSupported_memLp (d := d) ε t (originalSignedProductSymbol ε ha ht 0 0)
    (originalSignedProductSymbol_frozenSupported ε ha ht 0 0)
  exact spatialDensitySquareSandwich_trace_zero _
    (spatialCutoffCoefficientSymbols_integrable hf hL hfinite).1 ε t _ _ hk hk

theorem originalCutoffDisplacementChange_selfAdjoint
    (hf : SpatialCutoffAdmissible Ω L α f)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IsSelfAdjoint (originalCutoffDisplacementChange hf ε ha ht) := by
  rw [originalCutoffDisplacementChange_eq_difference,
    ContinuousLinearMap.isSelfAdjoint_iff', map_sub,
    (originalCutoffDisplacement_selfAdjoint hf ε ha ht).adjoint_eq,
    (originalSignedDisplacement_selfAdjoint Ω ε ha ht).adjoint_eq]

theorem originalCutoffDisplacementChange_localized_eq
    (hf : SpatialCutoffAdmissible Ω L α f)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (v : BoundedSymbol (Point d)) :
    v.operator volume * originalCutoffDisplacementChange hf ε ha ht * v.operator volume =
      spatialDensitySquareSandwich (spatialCutoffErrorSymbol hf) ε t
        (boundedSymbolMul v (originalSignedProductSymbol ε ha ht 0 0))
        (boundedSymbolMul v (originalSignedProductSymbol ε ha ht 0 0)) := by
  simp only [originalCutoffDisplacementChange, spatialDensitySquareSandwich,
    boundedSymbolMul_operator, mul_assoc]
  rw [boundedSymbol_operator_mul_comm volume (originalSignedProductSymbol ε ha ht 0 0) v]

theorem originalCutoffDisplacementChange_localized_kernel_and_trace
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (v : BoundedSymbol (Point d)) :
    let A := v.operator volume * originalCutoffDisplacementChange hf ε ha ht * v.operator volume
    let w := boundedSymbolMul v (originalSignedProductSymbol ε ha ht 0 0)
    IsTraceClass A ∧ operatorTrace A = 0 ∧
      (∀ u : FreeL2 d, A u =ᵐ[volume]
        fun ξ => ∫ η, spatialDensitySquareKernel (spatialCutoffErrorSymbol hf) w w ξ η * u η) ∧
      hilbertSchmidtSq A = ∫⁻ ξ : Point d, ∫⁻ η : Point d,
        ENNReal.ofReal (‖spatialDensitySquareKernel (spatialCutoffErrorSymbol hf) w w ξ η‖ ^ 2) := by
  let k := originalSignedProductSymbol (d := d) ε ha ht 0 0
  let w := boundedSymbolMul v k
  have hk := frozenSupported_memLp ε t k
    (originalSignedProductSymbol_frozenSupported ε ha ht 0 0)
  have hw : MemLp w.symbol 2 volume := hk.of_le_mul (c := (v.bound : ℝ))
    w.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => by
      change ‖v.symbol ξ * k.symbol ξ‖ ≤ v.bound * ‖k.symbol ξ‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (v.norm_le ξ) (norm_nonneg _))
  have hs (ξ : Point d) (hξ : frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0) :
      w.symbol ξ = 0 := by
    change v.symbol ξ * k.symbol ξ = 0
    rw [originalSignedProductSymbol_frozenSupported ε ha ht 0 0 ξ hξ, mul_zero]
  have hq := (spatialCutoffCoefficientSymbols_integrable hf hL hfinite).1
  have hc := spatialDensitySquareSandwich_trace_zero _ hq ε t w w hw hw
  have hK := spatialDensitySquareSandwich_kernel_and_hilbertSchmidtSq _ hq
    (fun _ => Complex.conj_ofReal _) ε t w w hs hs
  dsimp only
  rw [originalCutoffDisplacementChange_localized_eq]
  exact ⟨hc.1, hc.2, hK.1, hK.2⟩

theorem originalCutoffOrdinaryChange_expansion
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    let P := positionProjection Ω
    let E := spatialCutoffErrorOperator hf
    let U := (originalSignedProductSymbol ε ha ht 0 0).operator volume
    let V := (originalSignedProductSymbol ε ha ht 1 0).operator volume
    let K := (originalSignedProductSymbol ε ha ht 0 1).operator volume
    originalCutoffOrdinaryChange hf hL ε ha ht =
      V * E * U + U * E * V -
        U * E * K * P * U - U * P * K * E * U -
          U * E * K * E * U + (2 : ℂ) • originalCutoffGradientSandwich hf hL ε ha ht := by
  have hP : spatialCutoffPositionOperator hf = positionProjection Ω +
      spatialCutoffErrorOperator hf := by
    rw [spatialCutoffErrorOperator_eq_difference]
    abel
  dsimp only
  rw [originalCutoffOrdinaryChange, originalCutoffNumerator, originalSignedNumerator,
    originalCutoffDisplacementChange_eq_difference, hP]
  exact threeWeight_cutoff_decomposition _ _ _ _ _ _ _ _

theorem originalCutoffChanges_isTraceClass_and_selfAdjoint
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IsTraceClass (originalCutoffDisplacementChange hf ε ha ht) ∧
      IsSelfAdjoint (originalCutoffDisplacementChange hf ε ha ht) ∧
        IsTraceClass (originalCutoffOrdinaryChange hf hL ε ha ht) ∧
          IsSelfAdjoint (originalCutoffOrdinaryChange hf hL ε ha ht) := by
  have hU := (originalCutoffDisplacementChange_trace_zero hf hL hfinite ε ha ht).1
  have hUs := originalCutoffDisplacementChange_selfAdjoint hf ε ha ht
  refine ⟨hU, hUs, ?_, ?_⟩
  · exact ((originalCutoffNumerator_isTraceClass hf hL hfinite ε ha ht).sub
      (originalSignedNumerator_isTraceClass Ω hfinite ε ha ht)).sub hU
  · rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp only [originalCutoffOrdinaryChange, map_sub,
      (originalCutoffNumerator_selfAdjoint hf hL ε ha ht).adjoint_eq,
      (originalSignedNumerator_selfAdjoint Ω ε ha ht).adjoint_eq, hUs.adjoint_eq]

end HighDimensionalNeumannPolya
