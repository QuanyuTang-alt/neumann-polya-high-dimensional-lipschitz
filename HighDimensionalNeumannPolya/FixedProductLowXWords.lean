module

public import HighDimensionalNeumannPolya.PhysicalLowXCutoff

/-!
Finite words with actual retained-X multipliers and explicit budgets.
Every budget depends only on the fixed parameters, cutoff and powers;
the dimension threshold is common to all finite words and all domains.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def fixedProductLowXCommutatorConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z : FixedProductPowers) : ℝ :=
  Real.sqrt (fixedProductTailHeatConstant ε a ha δ T z.m z.n z.j (highXMarkConstant ε T))

def fixedProductLowXLetter (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (z : FixedProductPowers) :
    ProjectionLetter (FreeL2 d) :=
  symbolProjectionLetter (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z)
    (Real.toNNReal (fixedProductLowXCommutatorConstant ε a ha δ T z))

theorem fixedProductLowXLetter_bound (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (z : FixedProductPowers) :
    ((fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr z).bound : ℝ) =
      fixedProductLowXBound δ R z := rfl

theorem fixedProductLowXLetter_commutatorBound (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T t l R : ℝ) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (z : FixedProductPowers) :
    ((fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr z).commutatorBound : ℝ) =
      fixedProductLowXCommutatorConstant ε a ha δ T z :=
  Real.coe_toNNReal _ (Real.sqrt_nonneg _)

def fixedLowXProductBudget (δ R : ℝ) : List FixedProductPowers → ℝ
  | [] => 1
  | z :: zs => fixedProductLowXBound δ R z * fixedLowXProductBudget δ R zs

def fixedLowXCommutatorBudget (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) : List FixedProductPowers → ℝ
  | [] => 0
  | z :: zs => fixedProductLowXBound δ R z * fixedLowXCommutatorBudget ε a ha δ T R zs +
      fixedProductLowXCommutatorConstant ε a ha δ T z * fixedLowXProductBudget δ R zs

def fixedLowXTraceBudget (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) : List FixedProductPowers → ℝ
  | [] => 0
  | z :: zs => fixedProductLowXBound δ R z * fixedLowXTraceBudget ε a ha δ T R zs +
      fixedProductLowXCommutatorConstant ε a ha δ T z *
        fixedLowXCommutatorBudget ε a ha δ T R zs

theorem fixedProductLowXWord_budgets (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T t l R : ℝ) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (zs : List FixedProductPowers) :
    let letters := zs.map (fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr)
    projectionProductBudget letters = fixedLowXProductBudget δ R zs ∧
      projectionCommutatorBudget letters = fixedLowXCommutatorBudget ε a ha δ T R zs ∧
        projectionTraceBudget letters = fixedLowXTraceBudget ε a ha δ T R zs := by
  induction zs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons z zs ih =>
    dsimp only at ih ⊢
    simp only [List.map_cons, projectionProductBudget, projectionCommutatorBudget,
      projectionTraceBudget, fixedLowXProductBudget, fixedLowXCommutatorBudget,
      fixedLowXTraceBudget, fixedProductLowXLetter_bound, fixedProductLowXLetter_commutatorBound,
      ih.1, ih.2.1, ih.2.2]
    simp

theorem fixedProductLowXWord_freeProduct (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T t l R : ℝ) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (zs : List FixedProductPowers) :
    projectionFreeProduct (zs.map (fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr)) =
      (boundedSymbolProduct
        (zs.map (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr))).operator volume := by
  induction zs with
  | nil => exact (boundedSymbolOne_operator volume).symm
  | cons z zs ih =>
    simp only [List.map_cons, projectionFreeProduct, fixedProductLowXLetter,
      symbolProjectionLetter, boundedSymbolProduct, boundedSymbolMul_operator]
    rw [ih]

theorem fixedProductLowXLetter_controlled (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductPowers) :
    ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
      (fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr z) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hf := contDiff_physicalFixedProduct ε ha ht hl r hr z.m z.n z.j
  have hs := physicalFixedProduct_supported ε ha t l r z.m z.n z.j
  have hC := fixedProductEnvelopeConstant_nonneg ε ha hδ hT z.m z.n z.j
  have hc := physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr z.m z.n z.j
  let low := fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z
  let supported := supportedPolynomialBoundedSymbol (contDiff_physicalLowXCutoff t R hf)
    (hs.lowXCutoff R)
  have he : low.operator volume = supported.operator volume :=
    low.operator_eq_of_symbol_eq volume supported (by intro ξ; rfl)
  have hec : positionCommutator Ω low = positionCommutator Ω supported := by
    simp only [positionCommutator, he]
  have hheat := (hs.lowXCutoff R).commutator_heat_le Ω hfinite hpos hd
    (contDiff_physicalLowXCutoff t R hf)
    (mul_nonneg (mul_nonneg (by norm_num) hC) (highXMarkConstant_nonneg ε hT))
    (hc.lowXCutoff hf hC hT htT R) ht.le htT hp
  have hC₂ := fixedProductTailHeatConstant_nonneg ε ha δ T z.m z.n z.j (highXMarkConstant ε T)
  apply symbolProjectionLetter_controlled Ω (relativeHeatMass_nonneg Ω hfinite hpos hd)
  change hilbertSchmidtSq (positionCommutator Ω low) ≤ _
  rw [hec]
  rw [fixedProductLowXCommutatorConstant, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  rw [Real.sq_sqrt hC₂]
  simpa only [fixedProductTailHeatConstant, relativeHeatMass, mul_assoc] using hheat

theorem uniform_fixedProductLowXWords (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (_hδT : δ ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ R : ℝ, ∀ hR : 0 ≤ R, ∀ r : Point d,
            ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            ∀ zs : List FixedProductPowers, zs ≠ [] →
              let letters := zs.map (fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr)
              let Y := projectionWord (positionProjection Ω) letters
              let U := projectionFreeProduct letters
              IsTraceClass Y ∧
                ‖operatorTrace Y - (domainVolume (Ω : Set (Point d)) : ℂ) *
                  ∫ ξ, (zs.map (fun z =>
                    (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z).symbol ξ)).prod‖ ≤
                    fixedLowXTraceBudget ε a ha δ T R zs * relativeHeatMass Ω hfinite ∧
                IsHilbertSchmidt (Y - U * positionProjection Ω) ∧
                  IsHilbertSchmidt (Y - positionProjection Ω * U) ∧
                    hilbertSchmidtNorm (Y - U * positionProjection Ω) +
                      hilbertSchmidtNorm (Y - positionProjection Ω * U) ≤
                        4 * fixedLowXCommutatorBudget ε a ha δ T R zs *
                          Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (4 * (T + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨max D₀ 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR r hr zs hne
  dsimp only
  have hd4 : 4 ≤ d := (le_max_right D₀ 4).trans hd
  have hDd : (D₀ : ℝ) ≤ d := by exact_mod_cast (le_max_left D₀ 4).trans hd
  have hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (hδ.le.trans hδt)]
    linarith only [hD₀, hDd, htT]
  let symbols := zs.map (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr)
  let letters := zs.map (fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr)
  have hcontrol : ∀ u ∈ letters, ProjectionLetterControlled (positionProjection Ω)
      (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hu
    exact fixedProductLowXLetter_controlled Ω hfinite hpos hd4 ε ha hδ hδt htT hl hl2 hR hp r hr z
  have hs : ∀ u ∈ symbols, ∀ ξ : Point d,
      (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ → u.symbol ξ = 0 := by
    intro u hu
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hu
    exact supportedPolynomialBoundedSymbol_supported
      (contDiff_physicalLowXCutoff t R
        (contDiff_physicalFixedProduct ε ha (hδ.trans_le hδt) hl r hr z.m z.n z.j))
      ((physicalFixedProduct_supported ε ha t l r z.m z.n z.j).lowXCutoff R)
  have hfree := boundedSymbolProduct_position_trace Ω hfinite
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t) symbols
      (by exact fun hnil => hne (List.eq_nil_of_map_eq_nil hnil)) hs
  have he : projectionFreeProduct letters = (boundedSymbolProduct symbols).operator volume :=
    fixedProductLowXWord_freeProduct ε a ha δ T t l R hδ hδt hl hR r hr zs
  have hclass : IsTraceClass (positionProjection Ω * projectionFreeProduct letters *
      positionProjection Ω) := by rw [he]; exact hfree.1
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have htrace := projectionWord_relativeTrace (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω) hB letters hcontrol hclass
  have hred := projectionWord_reduction (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω) hB letters hcontrol
  have hbudget := fixedProductLowXWord_budgets ε a ha δ T t l R hδ hδt hl hR r hr zs
  dsimp only [letters] at htrace hred he
  dsimp only at hbudget
  refine ⟨htrace.1, ?_, hred.1, hred.2.1, ?_⟩
  · simpa only [he, hfree.2, hbudget.2.2, symbols, List.map_map, Function.comp_def] using htrace.2
  · simpa only [hbudget.2.1] using hred.2.2

end HighDimensionalNeumannPolya
