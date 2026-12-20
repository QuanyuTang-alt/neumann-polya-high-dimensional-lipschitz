module

public import HighDimensionalNeumannPolya.SourceLayerPieces

/-!
Actual position-projection commutators of source layers. The bound
retains the normalized domain heat loss and simultaneous exponential
decay in the layer index and the number of constrained coordinates.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourcePolynomialBoundedSymbol {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : PhysicalSourceSupported ε t f) : BoundedSymbol (Point d) :=
  supportedPolynomialBoundedSymbol hf hs.shift

theorem uniform_source_angular_lower_commutator (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C H : ℝ, ∀ f : Point d → ℝ,
            ∀ hs : PhysicalSourceSupported ε t f, ∀ hf : ContDiff ℝ 1 f,
              SourcePolynomialControl ε t N C f → ∀ s : Finset (Fin d),
                PhysicalBandSupported s f →
                  PhysicalLowerSupported (physicalLayerCoordinate ε t) H f →
                    hilbertSchmidtSq (positionCommutator Ω (sourcePolynomialBoundedSymbol hf hs)) ≤
                      ENNReal.ofReal (C ^ 2 * K *
                        Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32) *
                          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
                            normalizedHeatLoss Ω hfinite (1 / 4)) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_source_angular_lower_squares ε hT N
  obtain ⟨D', hD'⟩ := exists_nat_ge (4 * (T + 1 + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  have hheat : 0 ≤ 6 + 4 / tailHeatDeficit 1 :=
    add_nonneg (by norm_num)
      (div_nonneg (by norm_num) (tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)).le)
  refine ⟨(6 + 4 / tailHeatDeficit 1) * K, mul_nonneg hheat hK, max D (max D' 4), ?_⟩
  intro d hd Ω hfinite hpos t ht htT C H f hs hf hc s hb hl
  have hd4 : 4 ≤ d := (le_max_right D' 4).trans ((le_max_right D _).trans hd)
  have hDd : (D' : ℝ) ≤ d := by
    exact_mod_cast (le_max_left D' 4).trans ((le_max_right D _).trans hd)
  have hp : 2 * (|t + 1| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by linarith only [ht] : 0 ≤ t + 1)]
    linarith only [hD', hDd, htT]
  have hmass := hD d ((le_max_left D _).trans hd) t ht htT C H f hs hf hc s hb hl
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hnon : 0 ≤ C ^ 2 * K *
      Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32) :=
    mul_nonneg (mul_nonneg (sq_nonneg C) hK) (Real.exp_pos _).le
  have h := physicalRealSymbolCommutator_heat_le Ω hfinite hpos (by omega) hf
    (hs.integrable_source_squares hf hc ht hp e he).1
    (sourcePolynomialBoundedSymbol hf hs) (fun _ => rfl) hnon hnon (hmass e he).1
      (fun e he => ⟨(hs.integrable_source_squares hf hc ht hp e he).2, (hmass e he).2⟩)
  convert h using 1
  congr 1
  ring

theorem uniform_source_layer_commutator (ε : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C : ℝ, 0 ≤ C → ∀ f : Point d → ℝ,
            ∀ hs : PhysicalSourceSupported ε t f, ∀ hf : ContDiff ℝ 1 f,
              SourcePolynomialControl ε t N C f → ∀ s : Finset (Fin d),
                PhysicalBandSupported s f → ∀ n : ℕ,
                  hilbertSchmidtSq (positionCommutator Ω
                    (sourcePolynomialBoundedSymbol (contDiff_physicalSourceLayerPiece t n hf)
                      (hs.layerPiece n))) ≤
                    ENNReal.ofReal (C ^ 2 * K *
                      Real.exp (-(fullWeightExponent ε) * (n : ℝ) - (s.card : ℝ) / 32) *
                        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
                          normalizedHeatLoss Ω hfinite (1 / 4)) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_source_angular_lower_commutator ε hT (N + 1)
  refine ⟨4 * sourceLayerConstant ε ^ 2 * K * Real.exp (fullWeightExponent ε),
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hK) (Real.exp_pos _).le,
    D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT C hC f hs hf hc s hb n
  have h := hD d hd Ω hfinite hpos t ht htT (2 * C * sourceLayerConstant ε) ((n : ℝ) - 1)
    (physicalSourceLayerPiece ε t n f) (hs.layerPiece n)
    (contDiff_physicalSourceLayerPiece t n hf) (hc.layerPiece hf hC n) s
    (hb.layerPiece n) (hs.layerPiece_lowerSupported n)
  convert h using 1
  congr 1
  rw [show -(fullWeightExponent ε) * ((n : ℝ) - 1) - (s.card : ℝ) / 32 =
    fullWeightExponent ε + (-(fullWeightExponent ε) * (n : ℝ) - (s.card : ℝ) / 32) by ring,
    Real.exp_add]
  ring

theorem uniform_source_unrestricted_layer_commutator (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C : ℝ, 0 ≤ C → ∀ f : Point d → ℝ,
            ∀ hs : PhysicalSourceSupported ε t f, ∀ hf : ContDiff ℝ 1 f,
              SourcePolynomialControl ε t N C f → ∀ n : ℕ,
                hilbertSchmidtSq (positionCommutator Ω
                  (sourcePolynomialBoundedSymbol (contDiff_physicalSourceLayerPiece t n hf)
                    (hs.layerPiece n))) ≤
                  ENNReal.ofReal (C ^ 2 * K * Real.exp (-(fullWeightExponent ε) * (n : ℝ)) *
                    domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
                      normalizedHeatLoss Ω hfinite (1 / 4)) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_source_layer_commutator ε hT N
  refine ⟨K, hK, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT C hC f hs hf hc n
  have hb : PhysicalBandSupported (∅ : Finset (Fin d)) f := by
    intro y hy
    exact False.elim (hy (by intro i hi; exact False.elim (Finset.notMem_empty i hi)))
  simpa only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero] using
    hD d hd Ω hfinite hpos t ht htT C hC f hs hf hc ∅ hb n

end HighDimensionalNeumannPolya
