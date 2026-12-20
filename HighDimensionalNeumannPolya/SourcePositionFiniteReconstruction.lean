module

public import HighDimensionalNeumannPolya.SourcePositionLayerExponential
public import HighDimensionalNeumannPolya.SourceCyclicWordExponential

/-!
Exact finite bilinear reconstruction of all three actual source
position operators. Both endpoints use the same proved source cutoff.
Trace class and finite trace interchange are established on the actual
operators before the exponentially bounded layer cube is summed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem layerTupleMaximum_two {K : ℕ} (ns : Fin 2 → Fin (K + 1)) :
    layerTupleMaximum ns = max (ns 0).val (ns 1).val := by
  rw [layerTupleMaximum_succ, layerTupleMaximum_succ]
  simp [layerTupleMaximum, Fin.tail]

def sourcePositionLayerPair (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} (a b : SupportedComplexSourceFactor ε t d)
    {K : ℕ} (ns : Fin 2 → Fin (K + 1)) (k : PositionKernelKind) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  complexSourcePositionOperator Ω hτ (a.layer (ns 0).val).factor.smooth
    (b.layer (ns 1).val).factor.smooth
    (a.layer (ns 0).val).source (b.layer (ns 1).val).source k

theorem sourcePositionLayerPair_sum (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} (a b : SupportedComplexSourceFactor ε t d) (K : ℕ)
    (hK : ∀ u : SupportedComplexSourceFactor ε t d,
      (∑ n : Fin (K + 1), (u.layer n.val).symbol.operator volume) =
        u.symbol.operator volume) (k : PositionKernelKind) :
    (∑ ns : Fin 2 → Fin (K + 1), sourcePositionLayerPair Ω hτ a b ns k) =
      complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source k := by
  have hsum (L : FreeL2 d →L[ℂ] FreeL2 d) :
      (∑ n : Fin (K + 1), ∑ m : Fin (K + 1),
        (a.layer n.val).symbol.operator volume *
          (L * (b.layer m.val).symbol.operator volume)) =
        a.symbol.operator volume * (L * b.symbol.operator volume) := by
    simp_rw [← Finset.mul_sum]
    rw [hK b, ← Finset.sum_mul, hK a]
  rw [sum_fin_function_succ 1]
  simp_rw [sum_fin_function_succ 0]
  simp only [sourcePositionLayerPair, Fin.cons_zero, Fintype.sum_unique]
  cases k with
  | square => exact hsum _
  | damped => exact hsum _
  | error =>
    simp only [complexSourcePositionOperator, Finset.sum_sub_distrib]
    exact congrArg₂ (fun x y : FreeL2 d →L[ℂ] FreeL2 d => x - y) (hsum _) (hsum _)

theorem sourcePositionLayerPair_trace_sum (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} (a b : SupportedComplexSourceFactor ε t d) (K : ℕ)
    (hK : ∀ u : SupportedComplexSourceFactor ε t d,
      (∑ n : Fin (K + 1), (u.layer n.val).symbol.operator volume) =
        u.symbol.operator volume) (k : PositionKernelKind) :
    (∑ ns : Fin 2 → Fin (K + 1),
      operatorTrace (positionProjection Ω * sourcePositionLayerPair Ω hτ a b ns k)) =
        operatorTrace (positionProjection Ω *
          complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source k) := by
  have hc (ns : Fin 2 → Fin (K + 1)) :
      IsTraceClass (positionProjection Ω * sourcePositionLayerPair Ω hτ a b ns k) :=
    ((complexSourcePositionOperator_trace_zero Ω hfinite hτ
      (a.layer (ns 0).val).factor.smooth (b.layer (ns 1).val).factor.smooth
      (a.layer (ns 0).val).source (b.layer (ns 1).val).source k).1).comp_left _
  rw [← (operatorTrace_fintype_sum _ hc).2, ← Finset.mul_sum,
    sourcePositionLayerPair_sum Ω hτ a b K hK k]

theorem uniform_complex_source_position_exponential (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) (k : PositionKernelKind) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
            ∀ a b : SupportedComplexSourceFactor ε t d,
              a.factor.degree ≤ N → b.factor.degree ≤ M →
                a.factor.bound ≤ C → b.factor.bound ≤ D →
                  ∀ s u : Finset (Fin d),
                    ComplexPhysicalBandSupported s a.factor.value →
                      ComplexPhysicalBandSupported u b.factor.value →
                        ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                          let A := complexSourcePositionOperator Ω hτ
                            a.factor.smooth b.factor.smooth a.source b.source k
                          let R := Q * Real.exp (-sourcePositionWordRate ε *
                            (max s.card u.card : ℕ))
                          IsHilbertSchmidt A ∧
                            hilbertSchmidtNorm A ≤
                              k.amplitude τ * C * D * R * Real.sqrt (relativeHeatMass Ω hfinite) ∧
                            IsTraceClass (positionProjection Ω * A) ∧
                              ‖operatorTrace (positionProjection Ω * A)‖ ≤
                                k.amplitude τ * C * D * R * relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ :=
    uniform_complex_source_layer_position_exponential ε hT N M k
  let c := sourcePositionWordRate ε
  have hc : 0 < c := sourcePositionWordRate_pos ε
  refine ⟨Q * finiteLayerCubeBudget c 2,
    mul_nonneg hQ (finiteLayerCubeBudget_nonneg hc 2), d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos t ht htT C D hC hD a b ha hb haC hbD s u hs hu τ hτ
  obtain ⟨K, hK⟩ := exists_uniform_finite_source_layer_cutoff ε t d
  let A := fun ns : Fin 2 → Fin (K + 1) => sourcePositionLayerPair Ω hτ a b ns k
  let R := k.amplitude τ * C * D * Q
  have hR : 0 ≤ R := by have h := k.amplitude_nonneg τ; positivity
  have hB := relativeHeatMass_nonneg Ω hfinite hpos (hd₀.trans hd)
  have hl (ns : Fin 2 → Fin (K + 1)) :
      IsHilbertSchmidt (A ns) ∧
        hilbertSchmidtNorm (A ns) ≤ R *
          Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (max s.card u.card : ℕ))) *
            Real.sqrt (relativeHeatMass Ω hfinite) ∧
        IsTraceClass (positionProjection Ω * A ns) ∧
          ‖operatorTrace (positionProjection Ω * A ns)‖ ≤ R *
            Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (max s.card u.card : ℕ))) *
              relativeHeatMass Ω hfinite := by
    have h := h₀ d hd Ω hfinite hpos t ht htT C D hC hD a b ha hb haC hbD
      s u hs hu (ns 0).val (ns 1).val τ hτ
    dsimp only at h
    rw [← layerTupleMaximum_two] at h
    exact ⟨h.1, h.2.1.trans_eq (by dsimp only [R]; ring),
      h.2.2.1, h.2.2.2.trans_eq (by dsimp only [R]; ring)⟩
  have hsum := hilbertSchmidt_layer_cube_sum_le hc hR hB 2 K (max s.card u.card)
    A (fun ns => ⟨(hl ns).1, (hl ns).2.1⟩)
  have htrace := norm_layer_cube_sum_le hc hR hB 2 K (max s.card u.card)
    (fun ns => operatorTrace (positionProjection Ω * A ns)) (fun ns => (hl ns).2.2.2)
  change IsHilbertSchmidt (∑ ns, sourcePositionLayerPair Ω hτ a b ns k) ∧
    hilbertSchmidtNorm (∑ ns, sourcePositionLayerPair Ω hτ a b ns k) ≤ _ at hsum
  rw [sourcePositionLayerPair_sum Ω hτ a b K hK k] at hsum
  change ‖∑ ns, operatorTrace (positionProjection Ω * sourcePositionLayerPair Ω hτ a b ns k)‖ ≤ _
    at htrace
  rw [sourcePositionLayerPair_trace_sum Ω hfinite hτ a b K hK k] at htrace
  dsimp only
  exact ⟨hsum.1, hsum.2.trans_eq (by dsimp only [R, finiteLayerCubeBudget]; ring),
    ((complexSourcePositionOperator_trace_zero Ω hfinite hτ a.factor.smooth
      b.factor.smooth a.source b.source k).1).comp_left _,
    htrace.trans_eq (by dsimp only [R]; ring)⟩

end HighDimensionalNeumannPolya
