module

public import HighDimensionalNeumannPolya.SymbolProjectionWords
public import HighDimensionalNeumannPolya.SupportedFixedProducts
public import HighDimensionalNeumannPolya.SingleSupportedPositionTrace

/-!
Actual finite projection words in X^m k^(n+1) D^(-j).
The dimension threshold is uniform in all domains and finite lists.
The word budgets still contain the actual bounded multiplier norms;
uniformity under removal of the analytic cutoffs is separate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

structure FixedProductPowers where
  m : ℕ
  n : ℕ
  j : ℕ

variable {d : ℕ}

def fixedProductWordSymbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (z : FixedProductPowers) :
    BoundedSymbol (Point d) :=
  frozenFixedProductBoundedSymbol ε a ha t l ht hl r hr z.m z.n z.j

def fixedProductWordLetter (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T t l : ℝ)
    (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (z : FixedProductPowers) :
    ProjectionLetter (FreeL2 d) :=
  symbolProjectionLetter (fixedProductWordSymbol ε a ha t l ht hl r hr z)
    (Real.toNNReal (Real.sqrt (fixedProductHeatConstant ε a ha δ T z.m z.n z.j)))

theorem fixedProductWordLetter_controlled (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductPowers) :
    ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
      (fixedProductWordLetter ε a ha δ T t l (hδ.trans_le hδt) hl r hr z) := by
  have h := frozenFixedProductCommutator_heat_le Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hp r hr z.m z.n z.j
  apply symbolProjectionLetter_controlled Ω (relativeHeatMass_nonneg Ω hfinite hpos hd)
  simpa only [fixedProductWordSymbol, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    Real.sq_sqrt (fixedProductHeatConstant_nonneg ε ha δ T z.m z.n z.j),
    relativeHeatMass, mul_assoc] using h

theorem fixedProductWord_freeProduct (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T t l : ℝ)
    (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (zs : List FixedProductPowers) :
    projectionFreeProduct (zs.map (fixedProductWordLetter ε a ha δ T t l ht hl r hr)) =
      (boundedSymbolProduct (zs.map (fixedProductWordSymbol ε a ha t l ht hl r hr))).operator
        volume := by
  induction zs with
  | nil => exact (boundedSymbolOne_operator volume).symm
  | cons z zs ih =>
    simp only [List.map_cons, projectionFreeProduct, fixedProductWordLetter,
      symbolProjectionLetter, boundedSymbolProduct, boundedSymbolMul_operator]
    rw [ih]

theorem uniform_fixedProductProjectionWords (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (_hδT : δ ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            ∀ zs : List FixedProductPowers, zs ≠ [] →
              let letters := zs.map
                (fixedProductWordLetter ε a ha δ T t l (hδ.trans_le hδt) hl r hr)
              let Y := projectionWord (positionProjection Ω) letters
              let U := projectionFreeProduct letters
              IsTraceClass Y ∧
                ‖operatorTrace Y - (domainVolume (Ω : Set (Point d)) : ℂ) *
                  ∫ ξ, (zs.map (fun z =>
                    (fixedProductWordSymbol ε a ha t l (hδ.trans_le hδt) hl r hr z).symbol ξ)).prod‖ ≤
                      projectionTraceBudget letters * relativeHeatMass Ω hfinite ∧
                IsHilbertSchmidt (Y - U * positionProjection Ω) ∧
                  IsHilbertSchmidt (Y - positionProjection Ω * U) ∧
                    hilbertSchmidtNorm (Y - U * positionProjection Ω) +
                      hilbertSchmidtNorm (Y - positionProjection Ω * U) ≤
                        4 * projectionCommutatorBudget letters * Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (4 * (T + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨max D₀ 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr zs hne
  dsimp only
  have hd4 : 4 ≤ d := (le_max_right D₀ 4).trans hd
  have hDd : (D₀ : ℝ) ≤ d := by exact_mod_cast (le_max_left D₀ 4).trans hd
  have hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (hδ.le.trans hδt)]
    linarith only [hD₀, hDd, htT]
  let letters := zs.map (fixedProductWordLetter ε a ha δ T t l (hδ.trans_le hδt) hl r hr)
  let symbols := zs.map (fixedProductWordSymbol ε a ha t l (hδ.trans_le hδt) hl r hr)
  have hc : ∀ u ∈ letters, ProjectionLetterControlled (positionProjection Ω)
      (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hu
    exact fixedProductWordLetter_controlled Ω hfinite hpos hd4 ε ha hδ hδt htT hl hl2 hp r hr z
  have hs : ∀ u ∈ symbols, ∀ ξ : Point d,
      (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ → u.symbol ξ = 0 := by
    intro u hu
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hu
    exact supportedPolynomialBoundedSymbol_supported
      (contDiff_physicalFixedProduct ε ha (hδ.trans_le hδt) hl r hr z.m z.n z.j)
        (physicalFixedProduct_supported ε ha t l r z.m z.n z.j)
  have hsymbols : symbols ≠ [] := by
    intro hnil
    exact hne (List.eq_nil_of_map_eq_nil hnil)
  have hfree := boundedSymbolProduct_position_trace Ω hfinite
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t) symbols hsymbols hs
  have he : projectionFreeProduct letters = (boundedSymbolProduct symbols).operator volume :=
    fixedProductWord_freeProduct ε a ha δ T t l (hδ.trans_le hδt) hl r hr zs
  have hfreeClass : IsTraceClass (positionProjection Ω * projectionFreeProduct letters *
      positionProjection Ω) := by rw [he]; exact hfree.1
  have htrace := projectionWord_relativeTrace (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
      (relativeHeatMass_nonneg Ω hfinite hpos hd4) letters hc hfreeClass
  have hred := projectionWord_reduction (positionProjection Ω) (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd4) letters hc
  refine ⟨htrace.1, ?_, hred.1, hred.2.1, hred.2.2⟩
  simpa only [he, hfree.2, symbols, List.map_map, Function.comp_def] using htrace.2

end HighDimensionalNeumannPolya
