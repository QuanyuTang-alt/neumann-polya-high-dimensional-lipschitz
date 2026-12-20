module

public import HighDimensionalNeumannPolya.SourceCutoffGradientTrace
public import HighDimensionalNeumannPolya.OriginalCutoffSourceLayers

/-!
Transfer of the complete gradient heat estimate to the manuscript's
original fixed gradient sandwich. The enlarged auxiliary momentum
shell has no effect on the actual supported operator. Only literal
scalar identities of endpoint products with source layers are used.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem spatialCutoffGradientSandwich_time_invariant
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (t₀ t₁ : ℝ) (l u : BoundedSymbol (Point d))
    (hl₀ : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t₀ ξ < 0 → l.symbol ξ = 0)
    (hu₀ : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t₀ ξ < 0 → u.symbol ξ = 0)
    (hl₁ : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t₁ ξ < 0 → l.symbol ξ = 0)
    (hu₁ : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t₁ ξ < 0 → u.symbol ξ = 0) :
    l.operator volume * spatialCutoffGradientOperator hf hL
      (supportedMomentumShellTime (d := d) ε t₀) * u.operator volume =
    l.operator volume * spatialCutoffGradientOperator hf hL
      (supportedMomentumShellTime (d := d) ε t₁) * u.operator volume := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  exact (spatialCutoffGradientSandwich_kernel_and_hilbertSchmidtSq hf hL hfinite ε t₀ l u
    hl₀ hu₀).1 v |>.trans ((spatialCutoffGradientSandwich_kernel_and_hilbertSchmidtSq
      hf hL hfinite ε t₁ l u hl₁ hu₁).1 v).symm

theorem originalCutoffGradientSandwich_source_layer_eq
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
    v.operator volume * originalCutoffGradientSandwich hf₀ hL ε ha ht * w.operator volume =
      (complexSourceBoundedSymbol hb hsb).operator volume *
        spatialCutoffGradientOperator hf₀ hL (supportedMomentumShellTime (d := d) ε (t + 1)) *
          (complexSourceBoundedSymbol hc hsc).operator volume := by
  let k := originalSignedProductSymbol (d := d) ε ha ht 0 0
  let l := boundedSymbolMul v k
  let r := boundedSymbolMul w k
  have hs (b : BoundedSymbol (Point d)) (ξ : Point d)
      (hξ : frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0) :
      (boundedSymbolMul b k).symbol ξ = 0 := by
    simp only [boundedSymbolMul, k, originalSignedProductSymbol_frozenSupported ε ha ht 0 0 ξ hξ,
      mul_zero]
  have hs' (b : BoundedSymbol (Point d)) (ξ : Point d)
      (hξ : frozenXSymbol ε ((d : ℝ) / 2) (t + 1) ξ < 0) :
      (boundedSymbolMul b k).symbol ξ = 0 := by
    apply hs b ξ
    unfold frozenXSymbol at hξ ⊢
    linarith only [hξ]
  have hbase : v.operator volume * originalCutoffGradientSandwich hf₀ hL ε ha ht *
      w.operator volume = l.operator volume *
        spatialCutoffGradientOperator hf₀ hL (supportedMomentumShellTime (d := d) ε t) *
          r.operator volume := by
    simp only [l, r, boundedSymbolMul_operator, originalCutoffGradientSandwich, k, mul_assoc]
    rw [boundedSymbol_operator_mul_comm volume (originalSignedProductSymbol ε ha ht 0 0) w]
  have hl : l.operator volume = (complexSourceBoundedSymbol hb hsb).operator volume :=
    BoundedSymbol.operator_eq_of_symbol_eq _ volume _ hv
  have hr : r.operator volume = (complexSourceBoundedSymbol hc hsc).operator volume :=
    BoundedSymbol.operator_eq_of_symbol_eq _ volume _ hw
  rw [hbase, spatialCutoffGradientSandwich_time_invariant hf₀ hL hfinite ε t (t + 1) l r
    (hs v) (hs w) (hs' v) (hs' w), hl, hr]

theorem uniform_original_cutoff_gradient_source_layer_traceNorm (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f₀ : Point d → ℝ,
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
                                  originalCutoffGradientSandwich hf₀ hL ε ha ht * w.operator volume
                                IsTraceClass A ∧ traceNorm A ≤
                                  (L ^ 3 + L ^ 2) * C * D * K *
                                    Real.exp (-fullWeightExponent ε * ((n : ℝ) + m) / 2 -
                                      ((s.card : ℝ) + u.card) / 64) * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, d₀, hd₀, h₀⟩ := uniform_spatial_cutoff_gradient_source_layer_traceNorm ε hT N M
  refine ⟨K, hK, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite L hL f₀ hf₀ a ha t ht htT C D hC hD b c hsb hsc hb hc
    hbc hcc s u hs hu n m v w hv hw
  have he := originalCutoffGradientSandwich_source_layer_eq hf₀ hL hfinite ε ha ht v w
    (contDiff_physicalComplexSourceLayerPiece t n hb)
    (contDiff_physicalComplexSourceLayerPiece t m hc) (hsb.layerPiece n) (hsc.layerPiece m) hv hw
  dsimp only
  rw [he]
  exact h₀ d hd Ω hfinite L hL f₀ hf₀ t ht.le htT C D hC hD b c hsb hsc hb hc
    hbc hcc s u hs hu n m

end HighDimensionalNeumannPolya
