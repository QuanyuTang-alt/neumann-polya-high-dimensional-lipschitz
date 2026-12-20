module

public import HighDimensionalNeumannPolya.SourceCutoffLinearTraceHeat
public import HighDimensionalNeumannPolya.OriginalCutoffPerturbation

/-!
The uniform source-density estimates apply to the original, fixed
cutoff displacement change itself. Enlarging the auxiliary momentum
ball does not change the actual supported sandwich. The only
identification premises below are literal scalar source-layer
identities; no operator estimate or comparison is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem spatialDensitySquareSandwich_time_invariant
    (q : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x)
    (ε : ℝ≥0) (t₀ t₁ : ℝ) (l u : BoundedSymbol (Point d))
    (hl₀ : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t₀ ξ < 0 → l.symbol ξ = 0)
    (hu₀ : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t₀ ξ < 0 → u.symbol ξ = 0)
    (hl₁ : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t₁ ξ < 0 → l.symbol ξ = 0)
    (hu₁ : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t₁ ξ < 0 → u.symbol ξ = 0) :
    spatialDensitySquareSandwich q ε t₀ l u = spatialDensitySquareSandwich q ε t₁ l u := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  exact (spatialDensitySquareSandwich_kernel_and_hilbertSchmidtSq q hq hreal ε t₀ l u
    hl₀ hu₀).1 v |>.trans ((spatialDensitySquareSandwich_kernel_and_hilbertSchmidtSq
      q hq hreal ε t₁ l u hl₁ hu₁).1 v).symm

theorem originalCutoffDisplacementChange_two_symbols_eq
    (hf : SpatialCutoffAdmissible Ω L α f)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (v w : BoundedSymbol (Point d)) :
    v.operator volume * originalCutoffDisplacementChange hf ε ha ht * w.operator volume =
      spatialDensitySquareSandwich (spatialCutoffErrorSymbol hf) ε t
        (boundedSymbolMul v (originalSignedProductSymbol ε ha ht 0 0))
        (boundedSymbolMul w (originalSignedProductSymbol ε ha ht 0 0)) := by
  simp only [originalCutoffDisplacementChange, spatialDensitySquareSandwich,
    boundedSymbolMul_operator, mul_assoc]
  rw [boundedSymbol_operator_mul_comm volume (originalSignedProductSymbol ε ha ht 0 0) w]

theorem originalCutoffDisplacementChange_two_symbols_enlarged
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (v w : BoundedSymbol (Point d)) :
    v.operator volume * originalCutoffDisplacementChange hf ε ha ht * w.operator volume =
      spatialDensitySquareSandwich (spatialCutoffErrorSymbol hf) ε (t + 1)
        (boundedSymbolMul v (originalSignedProductSymbol ε ha ht 0 0))
        (boundedSymbolMul w (originalSignedProductSymbol ε ha ht 0 0)) := by
  have hs (b : BoundedSymbol (Point d)) (ξ : Point d)
      (hξ : frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0) :
      (boundedSymbolMul b (originalSignedProductSymbol ε ha ht 0 0)).symbol ξ = 0 := by
    simp only [boundedSymbolMul, originalSignedProductSymbol_frozenSupported ε ha ht 0 0 ξ hξ,
      mul_zero]
  have hs' (b : BoundedSymbol (Point d)) (ξ : Point d)
      (hξ : frozenXSymbol ε ((d : ℝ) / 2) (t + 1) ξ < 0) :
      (boundedSymbolMul b (originalSignedProductSymbol ε ha ht 0 0)).symbol ξ = 0 := by
    apply hs b ξ
    unfold frozenXSymbol at hξ ⊢
    linarith only [hξ]
  rw [originalCutoffDisplacementChange_two_symbols_eq]
  exact spatialDensitySquareSandwich_time_invariant _
    (spatialCutoffCoefficientSymbols_integrable hf hL hfinite).1
    (fun _ => Complex.conj_ofReal _) ε t (t + 1) _ _ (hs v) (hs w) (hs' v) (hs' w)

theorem originalCutoffDisplacementChange_source_layer_eq
    (hf₀ : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (v w : BoundedSymbol (Point d)) {b c : Point d → ℂ}
    (hb : ContDiff ℝ 1 b) (hc : ContDiff ℝ 1 c)
    (hsb : ComplexPhysicalSourceSupported ε t b)
    (hsc : ComplexPhysicalSourceSupported ε t c)
    (hv : ∀ ξ, v.symbol ξ * (originalSignedProductSymbol ε ha ht 0 0).symbol ξ =
      b (physicalMomentum ξ))
    (hw : ∀ ξ, w.symbol ξ * (originalSignedProductSymbol ε ha ht 0 0).symbol ξ =
      c (physicalMomentum ξ)) :
    v.operator volume * originalCutoffDisplacementChange hf₀ ε ha ht * w.operator volume =
      spatialDensitySquareSandwich (spatialCutoffErrorSymbol hf₀) ε (t + 1)
        (complexSourceBoundedSymbol hb hsb) (complexSourceBoundedSymbol hc hsc) := by
  have hv' : (boundedSymbolMul v (originalSignedProductSymbol ε ha ht 0 0)).operator volume =
      (complexSourceBoundedSymbol hb hsb).operator volume :=
    BoundedSymbol.operator_eq_of_symbol_eq _ volume _ hv
  have hw' : (boundedSymbolMul w (originalSignedProductSymbol ε ha ht 0 0)).operator volume =
      (complexSourceBoundedSymbol hc hsc).operator volume :=
    BoundedSymbol.operator_eq_of_symbol_eq _ volume _ hw
  rw [originalCutoffDisplacementChange_two_symbols_enlarged hf₀ hL hfinite]
  simp only [spatialDensitySquareSandwich, hv', hw']

theorem uniform_original_cutoff_source_layer_linear_trace (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f₀ : Point d → ℝ,
          ∀ hf₀ : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f₀,
            ∀ a : ℝ, ∀ ha : 0 < a, ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T →
              ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → ∀ b c : Point d → ℂ,
                ComplexPhysicalSourceSupported ε t b → ComplexPhysicalSourceSupported ε t c →
                  ContDiff ℝ 1 b → ContDiff ℝ 1 c →
                    ComplexSourcePolynomialControl ε t N C b →
                      ComplexSourcePolynomialControl ε t M D c →
                        ∀ s u : Finset (Fin d),
                          ComplexPhysicalBandSupported s b → ComplexPhysicalBandSupported u c →
                            ∀ n m : ℕ, ∀ v w : BoundedSymbol (Point d),
                              (∀ ξ, v.symbol ξ *
                                (originalSignedProductSymbol ε ha ht 0 0).symbol ξ =
                                  physicalComplexSourceLayerPiece ε t n b (physicalMomentum ξ)) →
                              (∀ ξ, w.symbol ξ *
                                (originalSignedProductSymbol ε ha ht 0 0).symbol ξ =
                                  physicalComplexSourceLayerPiece ε t m c (physicalMomentum ξ)) →
                                let A := v.operator volume *
                                  originalCutoffDisplacementChange hf₀ ε ha ht * w.operator volume
                                IsTraceClass A ∧ operatorTrace A = 0 ∧
                                  IsTraceClass (positionProjection Ω * A) ∧
                                    ‖operatorTrace (positionProjection Ω * A)‖ ≤
                                      Real.sqrt L * C * D * ((n : ℝ) + 3) ^ N *
                                        ((m : ℝ) + 3) ^ M * K *
                                          Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 -
                                            (max s.card u.card : ℕ) / 128) *
                                              relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, d₀, hd₀, h₀⟩ := uniform_complex_source_layer_cutoff_linear_trace ε hT N M
  refine ⟨K, hK, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f₀ hf₀ a ha t ht htT C D hC hD b c hsb hsc hb hc
    hbc hcc s u hs hu n m v w hv hw
  have he := originalCutoffDisplacementChange_source_layer_eq hf₀ hL hfinite ε ha ht v w
    (contDiff_physicalComplexSourceLayerPiece t n hb)
    (contDiff_physicalComplexSourceLayerPiece t m hc) (hsb.layerPiece n) (hsc.layerPiece m) hv hw
  dsimp only
  rw [he]
  exact h₀ d hd Ω hfinite hpos L hL f₀ hf₀ t ht.le htT C D hC hD b c hsb hsc hb hc
    hbc hcc s u hs hu n m

theorem uniform_original_cutoff_source_layer_square (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        ∀ L : ℝ, 0 ≤ L → ∀ f₀ : Point d → ℝ,
          ∀ hf₀ : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f₀,
            ∀ a : ℝ, ∀ ha : 0 < a, ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T →
              ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → ∀ b c : Point d → ℂ,
                ComplexPhysicalSourceSupported ε t b → ComplexPhysicalSourceSupported ε t c →
                  ContDiff ℝ 1 b → ContDiff ℝ 1 c →
                    ComplexSourcePolynomialControl ε t N C b →
                      ComplexSourcePolynomialControl ε t M D c →
                        ∀ s u : Finset (Fin d),
                          ComplexPhysicalBandSupported s b → ComplexPhysicalBandSupported u c →
                            ∀ n m : ℕ, ∀ v w : BoundedSymbol (Point d),
                              (∀ ξ, v.symbol ξ *
                                (originalSignedProductSymbol ε ha ht 0 0).symbol ξ =
                                  physicalComplexSourceLayerPiece ε t n b (physicalMomentum ξ)) →
                              (∀ ξ, w.symbol ξ *
                                (originalSignedProductSymbol ε ha ht 0 0).symbol ξ =
                                  physicalComplexSourceLayerPiece ε t m c (physicalMomentum ξ)) →
                                let A := v.operator volume *
                                  originalCutoffDisplacementChange hf₀ ε ha ht * w.operator volume
                                IsTraceClass A ∧ operatorTrace A = 0 ∧ IsHilbertSchmidt A ∧
                                  hilbertSchmidtSq A ≤ ENNReal.ofReal
                                    (L * C ^ 2 * D ^ 2 * ((n : ℝ) + 3) ^ (2 * N) *
                                      ((m : ℝ) + 3) ^ (2 * M) * K *
                                        Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
                                          (max s.card u.card : ℕ) / 64) *
                                            relativeHeatMass Ω hfinite) := by
  obtain ⟨K, hK, d₀, hd₀, h₀⟩ := uniform_complex_source_layer_cutoff_error_square ε hT N M
  refine ⟨K, hK, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite L hL f₀ hf₀ a ha t ht htT C D hC hD b c hsb hsc hb hc
    hbc hcc s u hs hu n m v w hv hw
  have he := originalCutoffDisplacementChange_source_layer_eq hf₀ hL hfinite ε ha ht v w
    (contDiff_physicalComplexSourceLayerPiece t n hb)
    (contDiff_physicalComplexSourceLayerPiece t m hc) (hsb.layerPiece n) (hsc.layerPiece m) hv hw
  have h := h₀ d hd Ω hfinite L _ hL f₀ hf₀ t ht.le htT C D hC hD b c hsb hsc hb hc
    hbc hcc s u hs hu n m
  dsimp only at h ⊢
  rw [he]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans_eq ?_⟩
  congr 1
  unfold relativeHeatMass
  ring

end HighDimensionalNeumannPolya
