module

public import HighDimensionalNeumannPolya.SourceCutoffRelativeTrace

/-!
The scalar linear trace estimate for the literal unweighted cutoff
displacement U = b*J*k*(L_f-L_1)*k*b*J. A supported scalar correction
is retained in the trace and in its explicit polynomial source bound.
The ordinary and central H-I factors can be inserted at degree twelve.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def originalCutoffAngularInverseSymbol (b : Point d → ℝ) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (q : BoundedSymbol (Point d)) : BoundedSymbol (Point d) :=
  boundedSymbolMul (angularBoundedSymbol b hb hv) q

theorem uniform_original_cutoff_scalar_trace (ε : ℝ≥0) {a T : ℝ}
    (ha : 0 < a) (hT : 0 ≤ T) (N P : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f : Point d → ℝ,
          ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
            ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T → ∀ M C D : ℝ,
              ∀ _hM : 0 ≤ M, 0 ≤ C → 0 ≤ D →
                ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b, ∀ hv : ∀ y, |b y| ≤ 1,
                  ∀ _hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                    ∀ J : ComplexSourceFactor ε t d, J.degree ≤ N → J.bound ≤ C →
                      ∀ q : BoundedSymbol (Point d),
                        (∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) →
                          ∀ v : SupportedComplexSourceFactor ε t d,
                            v.factor.degree ≤ P → v.factor.bound ≤ D →
                              ∀ s : Finset (Fin d), PhysicalBandSupported s b →
                                let w := originalCutoffAngularInverseSymbol b hb hv q
                                let U := w.operator volume * originalCutoffDisplacementChange hf ε ha ht *
                                  w.operator volume
                                IsTraceClass (positionProjection Ω * v.symbol.operator volume * U) ∧
                                  ‖operatorTrace (positionProjection Ω * v.symbol.operator volume * U)‖ ≤
                                    Real.sqrt L * (1 + M) ^ 2 * C ^ 2 * D * Q *
                                      Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) *
                                        relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_source_cutoff_relative_trace ε hT (N + 1) (N + 1) P
  let K := 4 * sourcePhysicalRootConstant ε a ha
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (sourcePhysicalRootConstant_nonneg ε ha)
  refine ⟨K ^ 2 * Q, by positivity, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f hf t ht htT M C D hM hC hD b hb hv hdb
    J hN hJC q hq v hP hvD s hs
  let A := controlledSignedEndpoint ε ha t b hM hb hv hdb J
  let w := originalCutoffAngularInverseSymbol b hb hv q
  have hR := sourcePhysicalRootConstant_nonneg ε ha
  have hdegree : A.factor.degree ≤ N + 1 := by
    change 1 + 0 + J.degree ≤ N + 1
    omega
  have hbound : A.factor.bound ≤ K * (1 + M) * C := by
    change 2 * (2 * sourcePhysicalRootConstant ε a ha * (1 + M)) * J.bound ≤ _
    exact (mul_le_mul_of_nonneg_left hJC (by positivity)).trans_eq (by dsimp only [K]; ring)
  have hband := controlledSignedEndpoint_band ε ha t b hM hb hv hdb J hs
  have hsymbol (ξ : Point d) :
      w.symbol ξ * (originalSignedProductSymbol ε ha ht 0 0).symbol ξ =
        A.factor.value (physicalMomentum ξ) := by
    change _ = physicalSignedEndpoint ε a t b J.value (physicalMomentum ξ)
    rw [physicalSignedEndpoint_symbol ε ha ht, hq]
    simp only [w, originalCutoffAngularInverseSymbol, boundedSymbolMul, angularBoundedSymbol]
    ring
  have he := originalCutoffDisplacementChange_source_layer_eq hf hL hfinite ε ha ht w w
    A.factor.smooth A.factor.smooth A.source A.source hsymbol hsymbol
  have h := h₀ d hd Ω hfinite hpos L hL f hf t ht.le htT
    (K * (1 + M) * C) (K * (1 + M) * C) D (by positivity) (by positivity) hD
    A A v hdegree hdegree hP hbound hbound hvD s s hband hband
  dsimp only
  rw [he]
  dsimp only at h
  exact ⟨h.1, h.2.trans_eq (by simp only [max_self]; ring)⟩

end HighDimensionalNeumannPolya
