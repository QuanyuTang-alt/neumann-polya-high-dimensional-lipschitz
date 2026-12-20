module

public import HighDimensionalNeumannPolya.RetainedCoefficientHaarApproximation
public import HighDimensionalNeumannPolya.BoundedSymbolScaling

/-!
Finite separated scalar sums are actual sums of source words. Every
parameter coefficient remains outside the word, and the genuine free
integral has the same exact finite expansion.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial ContDiff InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {α : Type*} [MeasurableSpace α]

def boundedSymbolListSum : List (BoundedSymbol α) → BoundedSymbol α
  | [] => boundedSymbolScalar 0
  | m :: ms => boundedSymbolAdd m (boundedSymbolListSum ms)

theorem boundedSymbolListSum_symbol (ms : List (BoundedSymbol α)) (x : α) :
    (boundedSymbolListSum ms).symbol x = (ms.map (fun m => m.symbol x)).sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change m.symbol x + (boundedSymbolListSum ms).symbol x = _
    rw [ih]
    rfl

theorem boundedSymbolListSum_operator (μ : Measure α) (ms : List (BoundedSymbol α)) :
    (boundedSymbolListSum ms).operator μ = (ms.map (fun m => m.operator μ)).sum := by
  induction ms with
  | nil =>
    change (boundedSymbolScalar (α := α) 0).operator μ = 0
    rw [boundedSymbolScalar_operator]
    change (0 : ℂ) • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 0
    exact zero_smul ℂ (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
  | cons m ms ih =>
    change (boundedSymbolAdd m (boundedSymbolListSum ms)).operator μ = _
    rw [boundedSymbolAdd_operator, ih]
    rfl

variable {d : ℕ}

def SeparatedScalarProfile.parameterValue (s : SeparatedScalarProfile)
    (t : ℝ) (r : Point d) : ℝ := s.parameter.profile (t, ‖r‖ ^ 2)

def SeparatedScalarProfile.frameSymbol (s : SeparatedScalarProfile)
    (ε : ℝ≥0) (t : ℝ) (r : Point d) (U : OrthogonalFrame d) : BoundedSymbol (Point d) :=
  boundedSymbolRealScale (s.parameterValue t r) (s.weight.symbol ε r 0 U)

def SeparatedScalarProfile.sourceLetter (s : SeparatedScalarProfile)
    (k : RadialKernelKind) : SourceFrameCompactLetter := ⟨s.weight, k⟩

theorem SeparatedScalarProfile.frameSymbol_eq_value (s : SeparatedScalarProfile)
    (ε : ℝ≥0) (t : ℝ) (r : Point d) (U : OrthogonalFrame d) (ξ : Point d) :
    (s.frameSymbol ε t r U).symbol ξ =
      (s.value (physicalScalarCoordinates ε ((d : ℝ) / 2) t r
        (frameIsometry U (physicalMomentum ξ))) : ℂ) := by
  let v := physicalScalarCoordinates ε ((d : ℝ) / 2) t r
    (frameIsometry U (physicalMomentum ξ))
  have hv : v 0 = shellX d 0 ξ := physicalScalarCoordinates_frame_radial ε t r U ξ
  change ((s.parameter.profile (t, ‖r‖ ^ 2) : ℝ) : ℂ) *
    ((s.radial.profile (shellX d 0 ξ) : ℂ) *
      ((s.angular.profile (v 1, v 2) : ℝ) : ℂ)) = _
  change _ = ((s.radial.profile (v 0) * s.angular.profile (v 1, v 2) *
    s.parameter.profile (t, ‖r‖ ^ 2) : ℝ) : ℂ)
  rw [hv, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

def separatedFrameSumSymbol (as : List SeparatedScalarProfile) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (U : OrthogonalFrame d) : BoundedSymbol (Point d) :=
  boundedSymbolListSum (as.map (fun s => s.frameSymbol ε t r U))

theorem separatedFrameSumSymbol_eq_sum (as : List SeparatedScalarProfile) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (U : OrthogonalFrame d) (ξ : Point d) :
    (separatedFrameSumSymbol as ε t r U).symbol ξ =
      (separatedScalarSum as (physicalScalarCoordinates ε ((d : ℝ) / 2) t r
        (frameIsometry U (physicalMomentum ξ))) : ℂ) := by
  unfold separatedFrameSumSymbol
  rw [boundedSymbolListSum_symbol, List.map_map]
  simp_rw [Function.comp_def, SeparatedScalarProfile.frameSymbol_eq_value]
  induction as with
  | nil => rfl
  | cons s as ih =>
    simpa only [List.map_cons, List.sum_cons, separatedScalarSum, Complex.ofReal_add] using
      congrArg (fun x : ℂ => (s.value
        (physicalScalarCoordinates ε ((d : ℝ) / 2) t r
          (frameIsometry U (physicalMomentum ξ))) : ℂ) + x) ih

theorem retainedSeparatedFrameSymbol_eq_separatedFrameSum (ε : ℝ≥0) (t : ℝ)
    (r : Point d) (q w : ℝ[X]) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (U : OrthogonalFrame d) :
    (retainedSeparatedFrameSymbol ε t r q w u α θ U).operator volume =
      (separatedFrameSumSymbol
        (separatedPolynomialProfiles (retainedSeparatedPolynomial q w) u α θ) ε t r U).operator
          volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rw [retainedSeparatedFrameSymbol_eq_sum, separatedFrameSumSymbol_eq_sum]

theorem separatedFrameSum_sourceWord (Ω : Opens (Point d)) (ε : ℝ≥0) (t : ℝ)
    (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ) (k : RadialKernelKind)
    (as : List SeparatedScalarProfile) (bs : List SourceFrameCompactLetter)
    (U : OrthogonalFrame d) :
    (separatedFrameSumSymbol as ε t r U).operator volume * k.operator Ω τ hτ *
      sourceFrameCompactWordOperator Ω 0 τ hτ ε r bs U =
        (as.map (fun s => (s.parameterValue t r : ℂ) •
          sourceFrameCompactWordOperator Ω 0 τ hτ ε r (s.sourceLetter k :: bs) U)).sum := by
  unfold separatedFrameSumSymbol
  rw [boundedSymbolListSum_operator, List.map_map]
  induction as with
  | nil => simp only [List.map_nil, List.sum_nil, zero_mul]
  | cons s as ih =>
    simp only [Function.comp_def] at ih
    simp only [List.map_cons, List.sum_cons, Function.comp_def, add_mul]
    rw [ih]
    congr 1
    rw [SeparatedScalarProfile.frameSymbol, boundedSymbolRealScale_operator, smul_mul_assoc,
      smul_mul_assoc]
    rfl

theorem separatedFrameSum_sourceTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (ε : ℝ≥0) (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (k : RadialKernelKind) (as : List SeparatedScalarProfile)
    (b : SourceFrameCompactLetter) (bs : List SourceFrameCompactLetter) (U : OrthogonalFrame d) :
    operatorTrace ((separatedFrameSumSymbol as ε t r U).operator volume *
      k.operator Ω τ hτ * sourceFrameCompactWordOperator Ω 0 τ hτ ε r (b :: bs) U) =
        (as.map (fun s => (s.parameterValue t r : ℂ) *
          operatorTrace (sourceFrameCompactWordOperator Ω 0 τ hτ ε r
            (s.sourceLetter k :: b :: bs) U))).sum := by
  have hclass (s : SeparatedScalarProfile) :=
    sourceFrameCompactWord_isTraceClass_of_length Ω hfinite 0 hτ ε r
      (s.sourceLetter k :: b :: bs) (by simp only [List.length_cons]; omega) U
  rw [separatedFrameSum_sourceWord]
  rw [(operatorTrace_list_sum as _ (fun s _ => (hclass s).smul (s.parameterValue t r : ℂ))).2]
  simp_rw [operatorTrace_smul (hclass _)]

theorem separatedFrameSum_freeIntegral (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (as : List SeparatedScalarProfile) (bs : List SourceFrameCompactLetter)
    (hne : bs ≠ []) (k : RadialKernelKind) (U : OrthogonalFrame d) :
    (∫ ξ : Point d, (separatedFrameSumSymbol as ε t r U).symbol ξ *
      scalarFrameWord ε r 0 bs U ξ) =
        (as.map (fun s => (s.parameterValue t r : ℂ) *
          ∫ ξ : Point d, scalarFrameWord ε r 0 (s.sourceLetter k :: bs) U ξ)).sum := by
  induction as with
  | nil =>
    simp only [separatedFrameSumSymbol, List.map_nil, boundedSymbolListSum,
      boundedSymbolScalar, zero_mul, integral_zero, List.sum_nil]
  | cons s as ih =>
    change (∫ ξ : Point d,
      ((s.frameSymbol ε t r U).symbol ξ + (separatedFrameSumSymbol as ε t r U).symbol ξ) *
        scalarFrameWord ε r 0 bs U ξ) = _
    simp_rw [add_mul]
    rw [integral_add (integrable_markedScalarFrameWord ε r 0 (s.frameSymbol ε t r U) bs hne U)
      (integrable_markedScalarFrameWord ε r 0 (separatedFrameSumSymbol as ε t r U) bs hne U), ih]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    change (∫ ξ : Point d,
      ((s.parameterValue t r : ℂ) * (s.weight.symbol ε r 0 U).symbol ξ) *
        scalarFrameWord ε r 0 bs U ξ) = _
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    rfl

theorem separatedFrameSum_relativeTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (ε : ℝ≥0) (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (a : SourceFrameCompactLetter) (as : List SeparatedScalarProfile)
    (b : SourceFrameCompactLetter) (bs : List SourceFrameCompactLetter) (U : OrthogonalFrame d) :
    sourceFrameCoefficientRelativeTrace Ω 0 τ hτ ε r a
      (separatedFrameSumSymbol as ε t r U) (b :: bs) U =
        (as.map (fun s => (s.parameterValue t r : ℂ) *
          sourceFrameRelativeTrace Ω 0 τ hτ ε r (s.sourceLetter a.kind :: b :: bs) U)).sum := by
  unfold sourceFrameCoefficientRelativeTrace
  rw [separatedFrameSum_sourceTrace Ω hfinite, separatedFrameSum_freeIntegral ε t r as
    (b :: bs) (List.cons_ne_nil _ _) a.kind U]
  have hfree (s : SeparatedScalarProfile) :
      sourceRadialFreeCoefficient Ω (sourceFrameRadialLetters (s.sourceLetter a.kind :: b :: bs)) =
        sourceRadialFreeCoefficient Ω (sourceFrameRadialLetters (a :: b :: bs)) := rfl
  simp_rw [sourceFrameRelativeTrace, hfree]
  induction as with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero, sub_zero]
  | cons s as ih =>
    convert congrArg (fun x : ℂ => (s.parameterValue t r : ℂ) *
      (operatorTrace (sourceFrameCompactWordOperator Ω 0 τ hτ ε r
        (s.sourceLetter a.kind :: b :: bs) U) -
        sourceRadialFreeCoefficient Ω (sourceFrameRadialLetters (a :: b :: bs)) *
          ∫ ξ : Point d, scalarFrameWord ε r 0 (s.sourceLetter a.kind :: b :: bs) U ξ) + x) ih using 1
    · simp only [List.map_cons, List.sum_cons]
      ring
    · rfl

theorem retainedSeparatedFrame_relativeTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (ε : ℝ≥0) (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (a : SourceFrameCompactLetter) (q w : ℝ[X]) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (b : SourceFrameCompactLetter)
    (bs : List SourceFrameCompactLetter) (U : OrthogonalFrame d) :
    sourceFrameCoefficientRelativeTrace Ω 0 τ hτ ε r a
      (retainedSeparatedFrameSymbol ε t r q w u α θ U) (b :: bs) U =
        ((separatedPolynomialProfiles (retainedSeparatedPolynomial q w) u α θ).map
          (fun s => (s.parameterValue t r : ℂ) *
            sourceFrameRelativeTrace Ω 0 τ hτ ε r
              (s.sourceLetter a.kind :: b :: bs) U)).sum := by
  let as := separatedPolynomialProfiles (retainedSeparatedPolynomial q w) u α θ
  have heSymbol (ξ : Point d) : (retainedSeparatedFrameSymbol ε t r q w u α θ U).symbol ξ =
      (separatedFrameSumSymbol as ε t r U).symbol ξ := by
    rw [retainedSeparatedFrameSymbol_eq_sum, separatedFrameSumSymbol_eq_sum]
  have heOp := retainedSeparatedFrameSymbol_eq_separatedFrameSum ε t r q w u α θ U
  calc
    _ = sourceFrameCoefficientRelativeTrace Ω 0 τ hτ ε r a
        (separatedFrameSumSymbol as ε t r U) (b :: bs) U := by
      unfold sourceFrameCoefficientRelativeTrace
      rw [heOp]
      simp_rw [heSymbol]
      rfl
    _ = _ := separatedFrameSum_relativeTrace Ω hfinite ε t r τ hτ a as b bs U

theorem retainedCoefficient_finiteSource_haar_approximation {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0) (R : ℝ)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (τ : ℝ≥0) (hτ : 0 < τ)
    (k : RadialKernelKind) (b : SourceFrameCompactLetter) (bs : List SourceFrameCompactLetter) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η → ∃ q w : ℝ[X],
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, δ ≤ t → ∀ r : Point d,
      (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
      let as := separatedPolynomialProfiles (retainedSeparatedPolynomial q w) u α θ
      let error (U : OrthogonalFrame d) :=
        (as.map (fun s => (s.parameterValue t r : ℂ) *
          sourceFrameRelativeTrace Ω 0 τ hτ ε r (s.sourceLetter k :: b :: bs) U)).sum -
            sourceFrameCoefficientRelativeTrace Ω 0 τ hτ ε r
              (retainedCoefficientAnchor u k (b :: bs))
              (retainedOriginalFrameSymbol ε ha hδ t R r z u α θ U) (b :: bs) U
      Integrable error (frameAverage d) ∧
        (∫ U, ‖error U‖ ∂frameAverage d) ≤ η * K * relativeHeatMass Ω hfinite ∧
          ‖∫ U, error U ∂frameAverage d‖ ≤ η * K * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, d₀, happrox⟩ :=
    retainedCoefficient_haar_relativeTrace_approximation ha hδ ε R z u α θ τ hτ k b bs
  refine ⟨K, hK, d₀, ?_⟩
  intro η hη
  obtain ⟨q, w, hqw⟩ := happrox η hη
  refine ⟨q, w, ?_⟩
  intro d hd Ω hfinite hpos t hδt r hr
  have h := hqw d hd Ω hfinite hpos t hδt r hr
  dsimp only at h ⊢
  unfold retainedCoefficientTraceError at h
  simp_rw [retainedSeparatedFrame_relativeTrace Ω hfinite] at h
  exact h

end HighDimensionalNeumannPolya
