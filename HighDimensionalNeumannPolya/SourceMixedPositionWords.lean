module

public import HighDimensionalNeumannPolya.SourceSinglePositionTrace
public import HighDimensionalNeumannPolya.SourceWordExponentialBounds

/-!
The entire complementary original word is retained when a cyclic
product has one displacement factor. Its scalar product includes every
multiplier, and an angular restriction on any one of these multipliers
survives in the combined right endpoint. Trace class is proved before
the cyclic rotation and the trace splitting.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceOriginalWordFactors {ε : ℝ≥0} {t : ℝ} :
    List (SourceWordPathFactor ε t d) → List (SupportedComplexSourceFactor ε t d)
  | [] => []
  | .multiplier a :: us => a :: sourceOriginalWordFactors us
  | .projection :: us => sourceOriginalWordFactors us

theorem mem_sourceOriginalWordFactors {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d) (us : List (SourceWordPathFactor ε t d)) :
    a ∈ sourceOriginalWordFactors us ↔ SourceWordPathFactor.multiplier a ∈ us := by
  induction us with
  | nil => simp only [sourceOriginalWordFactors, List.not_mem_nil]
  | cons u us ih =>
    cases u with
    | multiplier b =>
      simp only [sourceOriginalWordFactors, List.mem_cons, ih,
        SourceWordPathFactor.multiplier.injEq]
    | projection =>
      simp only [sourceOriginalWordFactors, List.mem_cons, ih]
      constructor
      · exact Or.inr
      · intro h
        rcases h with h | h
        · cases h
        · exact h

def sourceOriginalScalarSymbol {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceWordPathFactor ε t d)) : BoundedSymbol (Point d) :=
  boundedSymbolProduct ((sourceOriginalWordFactors us).map SupportedComplexSourceFactor.symbol)

theorem sourceOriginalScalarSymbol_operator {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceWordPathFactor ε t d)) :
    (sourceOriginalScalarSymbol us).operator volume = sourceOriginalFreeProduct us := by
  induction us with
  | nil => exact boundedSymbolOne_operator volume
  | cons u us ih =>
    cases u with
    | multiplier a =>
      change (boundedSymbolMul a.symbol (sourceOriginalScalarSymbol us)).operator volume = _
      rw [boundedSymbolMul_operator, ih]
      rfl
    | projection => exact ih

theorem sourceOriginalScalarSymbol_value {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceWordPathFactor ε t d)) (ξ : Point d) :
    (sourceOriginalScalarSymbol us).symbol ξ =
      complexSourceWordValue ((sourceOriginalWordFactors us).map
        SupportedComplexSourceFactor.factor) (physicalMomentum ξ) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | multiplier a =>
      change a.factor.value (physicalMomentum ξ) * (sourceOriginalScalarSymbol us).symbol ξ =
        a.factor.value (physicalMomentum ξ) * _
      rw [ih]
    | projection => exact ih

def sourceOriginalRightEndpoint {ε : ℝ≥0} {t : ℝ}
    (b : SupportedComplexSourceFactor ε t d)
    (us : List (SourceWordPathFactor ε t d)) : SupportedComplexSourceFactor ε t d where
  factor :=
    { value := complexSourceWordValue (b.factor :: (sourceOriginalWordFactors us).map
        SupportedComplexSourceFactor.factor)
      degree := complexSourceWordDegree (b.factor :: (sourceOriginalWordFactors us).map
        SupportedComplexSourceFactor.factor)
      bound := complexSourceWordBound (b.factor :: (sourceOriginalWordFactors us).map
        SupportedComplexSourceFactor.factor)
      bound_nonneg := complexSourceWordBound_nonneg _
      smooth := contDiff_complexSourceWordValue _
      control := complexSourcePolynomialControl_word _ }
  source := complexSourceWordValue_sourceSupported List.mem_cons_self b.source

theorem sourceOriginalRightEndpoint_band {ε : ℝ≥0} {t : ℝ}
    (b : SupportedComplexSourceFactor ε t d) (us : List (SourceWordPathFactor ε t d))
    (s : Finset (Fin d)) {a : SupportedComplexSourceFactor ε t d}
    (ha : SourceWordPathFactor.multiplier a ∈ us)
    (hs : ComplexPhysicalBandSupported s a.factor.value) :
    ComplexPhysicalBandSupported s (sourceOriginalRightEndpoint b us).factor.value := by
  apply complexSourceWordValue_bandSupported (a := a.factor) _ hs
  exact List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨a, (mem_sourceOriginalWordFactors a us).mpr ha, rfl⟩)

theorem sourceOriginalRightEndpoint_operator {ε : ℝ≥0} {t : ℝ}
    (b : SupportedComplexSourceFactor ε t d) (us : List (SourceWordPathFactor ε t d)) :
    (sourceOriginalRightEndpoint b us).symbol.operator volume =
      b.symbol.operator volume * sourceOriginalFreeProduct us := by
  rw [← sourceOriginalScalarSymbol_operator, ← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change b.factor.value (physicalMomentum ξ) *
    complexSourceWordValue ((sourceOriginalWordFactors us).map _) (physicalMomentum ξ) =
      b.factor.value (physicalMomentum ξ) * (sourceOriginalScalarSymbol us).symbol ξ
  rw [sourceOriginalScalarSymbol_value]

theorem complexSourcePositionOperator_mul_original_scalar (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a b : SupportedComplexSourceFactor ε t d)
    (us : List (SourceWordPathFactor ε t d)) (k : PositionKernelKind) :
    complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source k *
      sourceOriginalFreeProduct us =
        complexSourcePositionOperator Ω hτ a.factor.smooth
          (sourceOriginalRightEndpoint b us).factor.smooth a.source
          (sourceOriginalRightEndpoint b us).source k := by
  have h := sourceOriginalRightEndpoint_operator b us
  change (complexSourceBoundedSymbol (sourceOriginalRightEndpoint b us).factor.smooth
    (sourceOriginalRightEndpoint b us).source).operator volume =
      (complexSourceBoundedSymbol b.factor.smooth b.source).operator volume *
        sourceOriginalFreeProduct us at h
  cases k <;> simp only [complexSourcePositionOperator, sub_mul, mul_assoc, h]

theorem complexSourcePosition_mixed_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} (a b : SupportedComplexSourceFactor ε t d)
    (us : List (SourceWordPathFactor ε t d)) (k : PositionKernelKind)
    (hS : IsHilbertSchmidt
      (complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source k))
    (hE : IsHilbertSchmidt (sourceOriginalRightDefect Ω us))
    (hcombined : IsHilbertSchmidt
      (complexSourcePositionOperator Ω hτ a.factor.smooth
        (sourceOriginalRightEndpoint b us).factor.smooth a.source
        (sourceOriginalRightEndpoint b us).source k)) :
    let S := complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source k
    let I := ∫ z : Point d × Point d, ⟪positionKernel Ω z.1 z.2,
      complexSourcePositionKernel Ω τ a.factor.value
        (sourceOriginalRightEndpoint b us).factor.value k z.1 z.2⟫_ℂ ∂volume.prod volume
    IsTraceClass (S * sourceOriginalWord (positionProjection Ω) us) ∧
      operatorTrace (S * sourceOriginalWord (positionProjection Ω) us) =
        I + operatorTrace (S * sourceOriginalRightDefect Ω us) ∧
      ‖operatorTrace (S * sourceOriginalWord (positionProjection Ω) us) - I‖ ≤
        hilbertSchmidtNorm S * hilbertSchmidtNorm (sourceOriginalRightDefect Ω us) := by
  dsimp only
  let S := complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source k
  let S' := complexSourcePositionOperator Ω hτ a.factor.smooth
    (sourceOriginalRightEndpoint b us).factor.smooth a.source
    (sourceOriginalRightEndpoint b us).source k
  have htc := (complexSourcePositionOperator_trace_zero Ω hfinite hτ
    a.factor.smooth b.factor.smooth a.source b.source k).1
  have htc' := (complexSourcePositionOperator_trace_zero Ω hfinite hτ
    a.factor.smooth (sourceOriginalRightEndpoint b us).factor.smooth a.source
    (sourceOriginalRightEndpoint b us).source k).1
  change IsTraceClass S at htc
  change IsTraceClass S' at htc'
  have hpair := complexSourcePosition_projection_trace Ω hfinite hτ
    a.factor.smooth (sourceOriginalRightEndpoint b us).factor.smooth a.source
    (sourceOriginalRightEndpoint b us).source k hcombined
  have herror : IsTraceClass (S * sourceOriginalRightDefect Ω us) :=
    hilbertSchmidt_mul_isTraceClass hS hE
  have hsplit : S * sourceOriginalWord (positionProjection Ω) us =
      S' * positionProjection Ω + S * sourceOriginalRightDefect Ω us := by
    rw [show sourceOriginalWord (positionProjection Ω) us =
      sourceOriginalFreeProduct us * positionProjection Ω + sourceOriginalRightDefect Ω us by
        unfold sourceOriginalRightDefect; abel]
    rw [mul_add, ← mul_assoc, complexSourcePositionOperator_mul_original_scalar]
  have htrace : operatorTrace (S * sourceOriginalWord (positionProjection Ω) us) =
      operatorTrace (positionProjection Ω * S') + operatorTrace (S * sourceOriginalRightDefect Ω us) := by
    have hfirst : IsTraceClass (S' * positionProjection Ω) := htc'.comp_right (positionProjection Ω)
    have hcyc : operatorTrace (S' * positionProjection Ω) =
        operatorTrace (positionProjection Ω * S') :=
      (operatorTrace_cyclic htc' (positionProjection Ω)).symm
    rw [hsplit, operatorTrace_add hfirst herror, hcyc]
  refine ⟨htc.comp_right _, htrace.trans (by rw [hpair.2.2]), ?_⟩
  rw [htrace, hpair.2.2, add_sub_cancel_left]
  exact (norm_operatorTrace_le_traceNorm herror).trans (traceNorm_hilbertSchmidt_mul_le hS hE)

end HighDimensionalNeumannPolya
