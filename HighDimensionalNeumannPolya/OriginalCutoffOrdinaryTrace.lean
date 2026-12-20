module

public import HighDimensionalNeumannPolya.SourceCutoffOrdinaryRemainder
public import HighDimensionalNeumannPolya.OriginalCutoffQuadraticEndpoints

/-!
The complete literal F*Y*F from the manuscript's spatial cutoff.
All original multipliers and the original gradient are identified
with the proved source remainder, with an explicit common budget.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 800000 in
theorem originalCutoffOrdinaryChange_weighted_eq_source
    {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (b : Point d → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M) (J : ComplexSourceFactor ε t d)
    (q : BoundedSymbol (Point d)) (hq : ∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) :
    let v := originalCutoffWeightedSymbol ε t b hb hv q
    v.operator volume * originalCutoffOrdinaryChange hf hL ε ha ht * v.operator volume =
      sourceCutoffOrdinaryRemainder hf hL
        (controlledWeightedSignedEndpoint ε ha t b hM hb hv hd J)
        (controlledWeightedSignedXEndpoint ε ha t b hM hb hv hd J)
        (controlledSignedH ε ha t) := by
  let v := originalCutoffWeightedSymbol ε t b hb hv q
  let A := controlledWeightedSignedEndpoint ε ha t b hM hb hv hd J
  let X := controlledWeightedSignedXEndpoint ε ha t b hM hb hv hd J
  let K := (originalSignedProductSymbol (d := d) ε ha ht 0 0).operator volume
  let V := (originalSignedProductSymbol (d := d) ε ha ht 1 0).operator volume
  let H := (originalSignedProductSymbol (d := d) ε ha ht 0 1).operator volume
  let E := spatialCutoffErrorOperator hf
  let P := positionProjection Ω
  have hA : A.symbol.operator volume = v.operator volume * K :=
    controlledWeightedSignedEndpoint_operator ε ha ht b hM hb hv hd J q hq
  have hX : X.symbol.operator volume = v.operator volume * V :=
    controlledWeightedSignedXEndpoint_operator ε ha ht b hM hb hv hd J q hq
  have hKv : K * v.operator volume = v.operator volume * K :=
    boundedSymbol_operator_mul_comm volume _ _
  have hVv : V * v.operator volume = v.operator volume * V :=
    boundedSymbol_operator_mul_comm volume _ _
  have hG := originalCutoffGradientSandwich_source_layer_eq hf hL hfinite ε ha ht v v
    A.factor.smooth A.factor.smooth A.source A.source
    (controlledWeightedSignedEndpoint_symbol ε ha ht b hM hb hv hd J q hq)
    (controlledWeightedSignedEndpoint_symbol ε ha ht b hM hb hv hd J q hq)
  have he : v.operator volume * originalCutoffOrdinaryChange hf hL ε ha ht *
      v.operator volume =
      (v.operator volume * V) * E * (K * v.operator volume) +
        (v.operator volume * K) * E * (V * v.operator volume) -
        (v.operator volume * K) * E * H * P * (K * v.operator volume) -
        (v.operator volume * K) * P * H * E * (K * v.operator volume) -
        (v.operator volume * K) * E * H * E * (K * v.operator volume) +
        (2 : ℂ) • (v.operator volume * originalCutoffGradientSandwich hf hL ε ha ht *
          v.operator volume) := by
    rw [originalCutoffOrdinaryChange_expansion]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rfl
  dsimp only
  rw [he, hKv, hVv, ← hA, ← hX, hG]
  simp only [sourceCutoffOrdinaryRemainder, controlledSignedH_operator ε ha ht]
  rfl

def weightedCutoffSourceBudget (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (M C : ℝ) : ℝ :=
  1 + sourcePhysicalRootConstant ε a ha +
    2 * sourcePhysicalRootConstant ε a ha ^ 2 +
    (weightedSignedEndpointConstant ε ha + weightedSignedXEndpointConstant ε ha) * (1 + M) * C

theorem weightedCutoffSourceBudget_bounds (ε : ℝ≥0) {a M C : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hC : 0 ≤ C) :
    0 ≤ weightedCutoffSourceBudget ε ha M C ∧
      sourcePhysicalRootConstant ε a ha ≤ weightedCutoffSourceBudget ε ha M C ∧
      2 * sourcePhysicalRootConstant ε a ha ^ 2 ≤ weightedCutoffSourceBudget ε ha M C ∧
      weightedSignedEndpointConstant ε ha * (1 + M) * C ≤ weightedCutoffSourceBudget ε ha M C ∧
      weightedSignedXEndpointConstant ε ha * (1 + M) * C ≤ weightedCutoffSourceBudget ε ha M C := by
  have hr := sourcePhysicalRootConstant_nonneg ε ha
  have hk := weightedSignedEndpointConstant_nonneg ε ha
  have hx := weightedSignedXEndpointConstant_nonneg ε ha
  have hm : 0 ≤ (1 + M) * C := by positivity
  have hkp := mul_nonneg hk hm
  have hxp := mul_nonneg hx hm
  unfold weightedCutoffSourceBudget
  constructor
  · positivity
  constructor
  · nlinarith only [hr, hkp, hxp, sq_nonneg (sourcePhysicalRootConstant ε a ha)]
  constructor
  · nlinarith only [hr, hkp, hxp]
  constructor <;> nlinarith only [hr, hkp, hxp, sq_nonneg (sourcePhysicalRootConstant ε a ha)]

set_option maxHeartbeats 1600000 in
theorem uniform_original_weighted_cutoff_ordinary (ε : ℝ≥0) {a T : ℝ}
    (ha : 0 < a) (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f : Point d → ℝ,
          ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
            ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T → ∀ M C : ℝ, ∀ _hM : 0 ≤ M, 0 ≤ C →
              ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b, ∀ hv : ∀ y, |b y| ≤ 1,
                ∀ _hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                  ∀ J : ComplexSourceFactor ε t d, J.degree ≤ N → J.bound ≤ C →
                    ∀ q : BoundedSymbol (Point d),
                      (∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) →
                        ∀ s : Finset (Fin d), PhysicalBandSupported s b →
                          let v := originalCutoffWeightedSymbol ε t b hb hv q
                          let Y := v.operator volume * originalCutoffOrdinaryChange hf hL ε ha ht *
                            v.operator volume
                          IsTraceClass Y ∧ traceNorm Y ≤
                            (7 * L + 2 * Real.sqrt L + 2 * (L ^ 3 + L ^ 2)) *
                              (1 + weightedCutoffSourceBudget ε ha M C) ^ 4 * Q *
                                Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) *
                                  relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_source_cutoff_ordinary_remainder ε hT (N + 4)
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f hf t ht htT M C hM hC b hb hv hdb J hN hJC q hq s hs
  let A := controlledWeightedSignedEndpoint ε ha t b hM hb hv hdb J
  let X := controlledWeightedSignedXEndpoint ε ha t b hM hb hv hdb J
  let H := controlledSignedH (d := d) ε ha t
  let K := controlledSignedRoot (d := d) ε ha t
  have hAc := controlledWeightedSignedEndpoint_degree_bound ε ha t b hM hb hv hdb J hN hJC
  have hXc := controlledWeightedSignedXEndpoint_degree_bound ε ha t b hM hb hv hdb J hN hJC
  have hbnd := weightedCutoffSourceBudget_bounds ε ha hM hC
  have hHK : H.symbol.operator volume = K.symbol.operator volume * K.symbol.operator volume := by
    change (controlledSignedH (d := d) ε ha t).symbol.operator volume =
      (controlledSignedRoot ε ha t).symbol.operator volume *
        (controlledSignedRoot ε ha t).symbol.operator volume
    simp only [controlledSignedH_operator ε ha ht, controlledSignedRoot_operator ε ha ht,
      originalSignedProductSymbol_root_square ε ha ht]
  have h := h₀ d hd Ω hfinite hpos L hL f hf t ht.le htT
    (weightedCutoffSourceBudget ε ha M C) hbnd.1 A X H K
    (hAc.1.trans (by omega)) hXc.1 (by change 2 ≤ N + 4; omega) (by change 1 ≤ N + 4; omega)
    (hAc.2.trans hbnd.2.2.2.1) (hXc.2.trans hbnd.2.2.2.2)
    hbnd.2.2.1 hbnd.2.1 hHK s
    (controlledWeightedSignedEndpoint_band ε ha t b hM hb hv hdb J hs)
    (controlledWeightedSignedXEndpoint_band ε ha t b hM hb hv hdb J hs)
  dsimp only
  rw [originalCutoffOrdinaryChange_weighted_eq_source hf hL hfinite ε ha ht b hM hb hv hdb J q hq]
  exact h

end HighDimensionalNeumannPolya
