module

public import HighDimensionalNeumannPolya.SourceCutoffFiniteReconstruction
public import HighDimensionalNeumannPolya.OriginalCutoffGradientSourceLayers
public import HighDimensionalNeumannPolya.ControlledSignedSourceModels
public import HighDimensionalNeumannPolya.WeightedSourceCommutator

/-!
The manuscript's literal F*b*D_*^{-1} weights are included in the
actual source endpoints. Full finite reconstruction gives F*U*F and
the complete weighted gradient bound without a dimension-dependent
operator norm of F. The inverse root may be either continued source.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def originalCutoffWeightedSymbol (ε : ℝ≥0) (t : ℝ) (b : Point d → ℝ)
    (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (q : BoundedSymbol (Point d)) : BoundedSymbol (Point d) :=
  boundedSymbolMul (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t)
    (boundedSymbolMul (angularBoundedSymbol b hb hv) q)

def controlledWeightedSignedEndpoint (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (b : Point d → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) : SupportedComplexSourceFactor ε t d :=
  (controlledSignedWeightPart ε t).unitMul
    (controlledSignedEndpoint ε ha t b hM hb hv hd J)

def weightedSignedEndpointConstant (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) : ℝ :=
  8 * (1 + sourceWeightPartConstant ε) * sourcePhysicalRootConstant ε a ha

theorem weightedSignedEndpointConstant_nonneg (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    0 ≤ weightedSignedEndpointConstant ε ha := by
  have h := (physicalSourceWeightPartFactor (d := 0) ε 0).bound_nonneg
  change 0 ≤ sourceWeightPartConstant ε at h
  have hr := sourcePhysicalRootConstant_nonneg ε ha
  unfold weightedSignedEndpointConstant
  positivity

theorem controlledWeightedSignedEndpoint_degree_bound (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ) (b : Point d → ℝ) {M C : ℝ}
    (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M) (J : ComplexSourceFactor ε t d)
    {N : ℕ} (hN : J.degree ≤ N) (hC : J.bound ≤ C) :
    (controlledWeightedSignedEndpoint ε ha t b hM hb hv hd J).factor.degree ≤ N + 3 ∧
      (controlledWeightedSignedEndpoint ε ha t b hM hb hv hd J).factor.bound ≤
        weightedSignedEndpointConstant ε ha * (1 + M) * C := by
  constructor
  · change 2 + (1 + 0 + J.degree) ≤ N + 3
    omega
  · change 2 * (1 + sourceWeightPartConstant ε) *
      (2 * (2 * sourcePhysicalRootConstant ε a ha * (1 + M)) * J.bound) ≤ _
    have hW := (physicalSourceWeightPartFactor (d := d) ε t).bound_nonneg
    change 0 ≤ sourceWeightPartConstant ε at hW
    have hr := sourcePhysicalRootConstant_nonneg ε ha
    calc
      _ ≤ 2 * (1 + sourceWeightPartConstant ε) *
        (2 * (2 * sourcePhysicalRootConstant ε a ha * (1 + M)) * C) := by gcongr
      _ = _ := by unfold weightedSignedEndpointConstant; ring

theorem controlledWeightedSignedEndpoint_band (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ) (b : Point d → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M) (J : ComplexSourceFactor ε t d)
    {s : Finset (Fin d)} (hs : PhysicalBandSupported s b) :
    ComplexPhysicalBandSupported s
      (controlledWeightedSignedEndpoint ε ha t b hM hb hv hd J).factor.value :=
  SupportedComplexSourceFactor.unitMul_band _ _
    (controlledSignedEndpoint_band ε ha t b hM hb hv hd J hs)

theorem controlledWeightedSignedEndpoint_symbol (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (b : Point d → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M) (J : ComplexSourceFactor ε t d)
    (q : BoundedSymbol (Point d)) (hq : ∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ)
    (ξ : Point d) :
    (originalCutoffWeightedSymbol ε t b hb hv q).symbol ξ *
      (originalSignedProductSymbol ε ha ht 0 0).symbol ξ =
        (controlledWeightedSignedEndpoint ε ha t b hM hb hv hd J).factor.value
          (physicalMomentum ξ) := by
  change _ = (1 + (physicalSourceWeightPartFactor ε t).value (physicalMomentum ξ)) *
    physicalSignedEndpoint ε a t b J.value (physicalMomentum ξ)
  rw [physicalSourceWeightPartFactor_literal, physicalSignedEndpoint_symbol ε ha ht, hq]
  simp only [originalCutoffWeightedSymbol, boundedSymbolMul, angularBoundedSymbol]
  ring

theorem originalCutoffWeightedSymbol_operator (ε : ℝ≥0) (t : ℝ) (b : Point d → ℝ)
    (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1) (q : BoundedSymbol (Point d)) :
    (originalCutoffWeightedSymbol ε t b hb hv q).operator volume =
      (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume *
        ((angularBoundedSymbol b hb hv).operator volume * q.operator volume) := by
  simp only [originalCutoffWeightedSymbol, boundedSymbolMul_operator]

theorem uniform_original_weighted_cutoff_displacement (ε : ℝ≥0) {a T : ℝ}
    (ha : 0 < a) (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f₀ : Point d → ℝ,
          ∀ hf₀ : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f₀,
            ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T → ∀ M C : ℝ, ∀ _hM : 0 ≤ M, 0 ≤ C →
              ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b, ∀ hv : ∀ y, |b y| ≤ 1,
                ∀ _hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                  ∀ J : ComplexSourceFactor ε t d, J.degree ≤ N → J.bound ≤ C →
                    ∀ q : BoundedSymbol (Point d),
                      (∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) →
                        ∀ s : Finset (Fin d), PhysicalBandSupported s b →
                          let v := originalCutoffWeightedSymbol ε t b hb hv q
                          let A := v.operator volume * originalCutoffDisplacementChange hf₀ ε ha ht *
                            v.operator volume
                          let R := (1 + M) ^ 2 * C ^ 2 * Q *
                            Real.exp (-sourcePositionWordRate ε * (s.card : ℝ))
                          IsTraceClass A ∧ operatorTrace A = 0 ∧ IsHilbertSchmidt A ∧
                            hilbertSchmidtNorm A ≤ Real.sqrt L * R *
                              Real.sqrt (relativeHeatMass Ω hfinite) ∧
                            IsTraceClass (positionProjection Ω * A) ∧
                              ‖operatorTrace (positionProjection Ω * A)‖ ≤
                                Real.sqrt L * R * relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_complex_source_cutoff_exponential ε hT (N + 3) (N + 3)
  let K := weightedSignedEndpointConstant ε ha
  have hK : 0 ≤ K := weightedSignedEndpointConstant_nonneg ε ha
  refine ⟨K ^ 2 * Q, by positivity, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f₀ hf₀ t ht htT M C hM hC b hb hv hdb J hN hJC q hq s hs
  let A := controlledWeightedSignedEndpoint ε ha t b hM hb hv hdb J
  let v := originalCutoffWeightedSymbol ε t b hb hv q
  have hAc := controlledWeightedSignedEndpoint_degree_bound ε ha t b hM hb hv hdb J hN hJC
  have hAs := controlledWeightedSignedEndpoint_band ε ha t b hM hb hv hdb J hs
  have h := h₀ d hd Ω hfinite hpos L hL f₀ hf₀ t ht.le htT
    (K * (1 + M) * C) (K * (1 + M) * C) (by positivity) (by positivity)
    A A hAc.1 hAc.1 hAc.2 hAc.2 s s hAs hAs
  have he := originalCutoffDisplacementChange_source_layer_eq hf₀ hL hfinite ε ha ht v v
    A.factor.smooth A.factor.smooth A.source A.source
    (controlledWeightedSignedEndpoint_symbol ε ha ht b hM hb hv hdb J q hq)
    (controlledWeightedSignedEndpoint_symbol ε ha ht b hM hb hv hdb J q hq)
  dsimp only at h ⊢
  rw [he]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans_eq ?_,
    h.2.2.2.2.1, h.2.2.2.2.2.trans_eq ?_⟩ <;> simp only [max_self] <;> ring

theorem uniform_original_weighted_cutoff_gradient (ε : ℝ≥0) {a T : ℝ}
    (ha : 0 < a) (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f₀ : Point d → ℝ,
          ∀ hf₀ : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f₀,
            ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T → ∀ M C : ℝ, ∀ _hM : 0 ≤ M, 0 ≤ C →
              ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b, ∀ hv : ∀ y, |b y| ≤ 1,
                ∀ _hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                  ∀ J : ComplexSourceFactor ε t d, J.degree ≤ N → J.bound ≤ C →
                    ∀ q : BoundedSymbol (Point d),
                      (∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) →
                        ∀ s : Finset (Fin d), PhysicalBandSupported s b →
                          let v := originalCutoffWeightedSymbol ε t b hb hv q
                          let A := v.operator volume * originalCutoffGradientSandwich hf₀ hL ε ha ht *
                            v.operator volume
                          IsTraceClass A ∧ traceNorm A ≤
                            (L ^ 3 + L ^ 2) * (1 + M) ^ 2 * C ^ 2 * Q *
                              Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) *
                                relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_spatial_cutoff_gradient_exponential ε hT (N + 3) (N + 3)
  let K := weightedSignedEndpointConstant ε ha
  have hK : 0 ≤ K := weightedSignedEndpointConstant_nonneg ε ha
  refine ⟨K ^ 2 * Q, by positivity, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f₀ hf₀ t ht htT M C hM hC b hb hv hdb J hN hJC q hq s hs
  let A := controlledWeightedSignedEndpoint ε ha t b hM hb hv hdb J
  let v := originalCutoffWeightedSymbol ε t b hb hv q
  have hAc := controlledWeightedSignedEndpoint_degree_bound ε ha t b hM hb hv hdb J hN hJC
  have hAs := controlledWeightedSignedEndpoint_band ε ha t b hM hb hv hdb J hs
  have h := h₀ d hd Ω hfinite hpos L hL f₀ hf₀ t ht.le htT
    (K * (1 + M) * C) (K * (1 + M) * C) (by positivity) (by positivity)
    A A hAc.1 hAc.1 hAc.2 hAc.2 s s hAs hAs
  have he := originalCutoffGradientSandwich_source_layer_eq hf₀ hL hfinite ε ha ht v v
    A.factor.smooth A.factor.smooth A.source A.source
    (controlledWeightedSignedEndpoint_symbol ε ha ht b hM hb hv hdb J q hq)
    (controlledWeightedSignedEndpoint_symbol ε ha ht b hM hb hv hdb J q hq)
  dsimp only at h ⊢
  rw [he]
  exact ⟨h.1, h.2.trans_eq (by simp only [max_self]; ring)⟩

theorem uniform_original_weighted_cutoff_commutator (ε : ℝ≥0) {a T : ℝ}
    (ha : 0 < a) (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T →
          ∀ M C : ℝ, ∀ _hM : 0 ≤ M, 0 ≤ C →
            ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b, ∀ hv : ∀ y, |b y| ≤ 1,
              ∀ _hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                ∀ J : ComplexSourceFactor ε t d, J.degree ≤ N → J.bound ≤ C →
                  ∀ q : BoundedSymbol (Point d),
                    (∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) →
                      ∀ s : Finset (Fin d), PhysicalBandSupported s b →
                        let v := originalCutoffWeightedSymbol ε t b hb hv q
                        let k := (originalSignedProductSymbol ε ha ht 0 0).operator volume
                        let h := (originalSignedProductSymbol ε ha ht 0 1).operator volume
                        let A := h * (positionProjection Ω * (v.operator volume * k) -
                          (v.operator volume * k) * positionProjection Ω)
                        IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                          (1 + 2 * sourcePhysicalRootConstant ε a ha ^ 2) *
                            (1 + weightedSignedEndpointConstant ε ha * (1 + M) * C) * Q *
                              Real.exp (-sourceLayerWordRate ε * (s.card : ℝ)) *
                                Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_weighted_source_commutator ε hT (N + 3)
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos t ht htT M C hM hC b hb hv hdb J hN hJC q hq s hs
  let A := controlledWeightedSignedEndpoint ε ha t b hM hb hv hdb J
  let H := controlledSignedH (d := d) ε ha t
  let v := originalCutoffWeightedSymbol ε t b hb hv q
  have hAc := controlledWeightedSignedEndpoint_degree_bound ε ha t b hM hb hv hdb J hN hJC
  have hAs := controlledWeightedSignedEndpoint_band ε ha t b hM hb hv hdb J hs
  have he : A.symbol.operator volume =
      v.operator volume * (originalSignedProductSymbol ε ha ht 0 0).operator volume := by
    rw [← boundedSymbolMul_operator]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    exact (controlledWeightedSignedEndpoint_symbol ε ha ht b hM hb hv hdb J q hq ξ).symm
  have h := h₀ d hd Ω hfinite hpos t ht.le htT
    (2 * sourcePhysicalRootConstant ε a ha ^ 2)
    (weightedSignedEndpointConstant ε ha * (1 + M) * C) (by positivity)
    (by have h := weightedSignedEndpointConstant_nonneg ε ha; positivity)
    H A (by change 2 ≤ N + 3; omega) hAc.1 (le_refl _) hAc.2 s hAs
  dsimp only at h ⊢
  rw [he, controlledSignedH_operator ε ha ht] at h
  exact h

end HighDimensionalNeumannPolya
