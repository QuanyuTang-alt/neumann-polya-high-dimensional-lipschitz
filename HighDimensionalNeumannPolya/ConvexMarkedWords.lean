module

public import HighDimensionalNeumannPolya.ConvexMarkedCommutators
public import HighDimensionalNeumannPolya.MarkedOpenProjectionWords
public import HighDimensionalNeumannPolya.MarkedCyclicTaylor

/-!
Arbitrary finite projection words along the actual convex interpolation.
All intermediate retained and increment factors are merged exactly;
the high gain is retained in both the cyclic and open-end estimates.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem convexLowXLetter_bound (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T t l R s : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (u : FixedProductPowers) :
    ((convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr u).bound : ℝ) =
      fixedProductLowXBound δ (2 * R) u := rfl

theorem convexLowXLetter_commutatorBound (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T t l R s : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (u : FixedProductPowers) :
    ((convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr u).commutatorBound : ℝ) =
      fixedProductLowXCommutatorConstant ε a ha δ T u :=
  Real.coe_toNNReal _ (Real.sqrt_nonneg _)

theorem convexLowXWord_productBudget (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T t l R s : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (us : List FixedProductPowers) :
    projectionProductBudget (us.map (convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr)) =
      fixedLowXProductBudget δ (2 * R) us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, projectionProductBudget, convexLowXLetter_bound,
      fixedLowXProductBudget, ih]

theorem convexLowXPrefix_budgets {α : Type*} (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T t l R s : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (advance : α → FixedProductPowers → α) (C : α → ℝ) (z : α) (us : List FixedProductPowers) :
    let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
    prefixTraceBudget advance C letter z us =
      fixedLowXPrefixTraceBudget ε a ha δ T (2 * R) advance C z us ∧
      prefixHilbertSchmidtBudget advance C letter z us =
        fixedLowXPrefixHilbertSchmidtBudget δ (2 * R) advance C z us := by
  induction us generalizing z with
  | nil => exact ⟨rfl, rfl⟩
  | cons u us ih =>
    dsimp only
    simp only [prefixTraceBudget, prefixHilbertSchmidtBudget, fixedLowXPrefixTraceBudget,
      fixedLowXPrefixHilbertSchmidtBudget, convexLowXLetter_bound, convexLowXLetter_commutatorBound,
      convexLowXWord_productBudget, (ih (advance z u)).1, (ih (advance z u)).2]
    trivial

theorem convexLowXWord_freeProduct (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T t l R s : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (us : List FixedProductPowers) :
    let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
    let symbol (u : FixedProductPowers) := convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
      ⟨u, 1, 0⟩ (by norm_num)
    projectionFreeProduct (us.map letter) = (boundedSymbolProduct (us.map symbol)).operator volume := by
  induction us with
  | nil => exact (boundedSymbolOne_operator volume).symm
  | cons u us ih =>
    dsimp only at ih ⊢
    simp only [List.map_cons, projectionFreeProduct, convexLowXLetter, symbolProjectionLetter,
      boundedSymbolProduct, boundedSymbolMul_operator]
    rw [ih]

theorem convexRetainedMarkedWord_trace_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : ConvexRetainedPowers)
    (us : List FixedProductPowers) :
    let P := positionProjection Ω
    let m := convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z
    let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
    let C := convexRetainedMarkedCommutatorConstant ε a ha δ T k
    IsTraceClass (P * m.operator volume * projectionWord P (us.map letter)) ∧
      ‖operatorTrace (P * m.operator volume * projectionWord P (us.map letter)) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, m.symbol ξ * (us.map (fun u =>
            (convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
              ⟨u, 1, 0⟩ (by norm_num)).symbol ξ)).prod‖ ≤
        fixedProductMarkGain ε k H *
          fixedLowXPrefixTraceBudget ε a ha δ T (2 * R) ConvexRetainedPowers.advance C z us *
            relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let m (z : ConvexRetainedPowers) :=
    convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z
  let M (z : ConvexRetainedPowers) := (m z).operator volume
  let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
  let C := convexRetainedMarkedCommutatorConstant ε a ha δ T k
  let symbol (u : FixedProductPowers) :=
    convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr ⟨u, 1, 0⟩ (by norm_num)
  have hmerge (z : ConvexRetainedPowers) (u : FixedProductPowers) (_hu : u ∈ us) :
      M (z.advance u) = M z * (letter u).operator :=
    (convexMarkedRetainedSymbol_mul_letter ε ha hδ hδt hl hR hs hs1 r hr k H z u).symm
  have hmarked (z : ConvexRetainedPowers) :
      IsHilbertSchmidt (M z * P - P * M z) ∧ hilbertSchmidtNorm (M z * P - P * M z) ≤
        fixedProductMarkGain ε k H * C z * Real.sqrt (relativeHeatMass Ω hfinite) :=
    convexMarkedRetainedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT hl hl2
      hs hs1 hp r hr R k hH z
  have hc (u : FixedProductPowers) (_hu : u ∈ us) :
      ProjectionLetterControlled P (relativeHeatMass Ω hfinite) (letter u) :=
    convexLowXLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR hs hs1 hp r hr u
  let n := boundedSymbolMul (m z) (boundedSymbolProduct (us.map symbol))
  have he : n.operator volume = M z * projectionFreeProduct (us.map letter) := by
    rw [convexLowXWord_freeProduct]
    exact boundedSymbolMul_operator volume _ _
  have hn (ξ : Point d) (hξ : (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖) :
      n.symbol ξ = 0 := by
    change (m z).symbol ξ * _ = 0
    have hms : (m z).symbol ξ = 0 := supportedPolynomialBoundedSymbol_supported
      (contDiff_physicalConvexMarkedRetainedProduct ε ha (hδ.trans_le hδt) hl r hr R s k H z)
      (physicalConvexMarkedRetainedProduct_supported ε ha t l r R s k H z) ξ hξ
    rw [hms, zero_mul]
  have hfree := supported_symbol_corner_trace Ω hfinite n (frozenFrequencyRadius ε ((d : ℝ) / 2) t) hn
  have hfreeClass : IsTraceClass (P * (M z * projectionFreeProduct (us.map letter)) * P) := by
    rw [← he]
    exact hfree.1
  have h := projectionPrefix_relativeTrace P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (fixedProductMarkGain_pos ε k H).le M ConvexRetainedPowers.advance C (fun _ => Real.sqrt_nonneg _)
    letter us hmerge hmarked hc z hfreeClass
  have hb := (convexLowXPrefix_budgets ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
    ConvexRetainedPowers.advance C z us).1
  dsimp only at hb ⊢
  refine ⟨h.1, ?_⟩
  have htrace := h.2
  rw [← he, hfree.2] at htrace
  dsimp only [letter] at htrace
  rw [hb] at htrace
  simpa only [n, boundedSymbolMul, boundedSymbolProduct_symbol, List.map_map,
    Function.comp_def] using htrace

def convexRetainedMarkedOpenBudget (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (k : FixedProductMarkKind) (z : ConvexRetainedPowers)
    (us : List FixedProductPowers) (v : FixedProductPowers) : ℝ :=
  let C := convexRetainedMarkedCommutatorConstant ε a ha δ T k
  (fixedLowXPrefixHilbertSchmidtBudget δ (2 * R) ConvexRetainedPowers.advance C z us +
    C (us.foldl ConvexRetainedPowers.advance z) + C z * fixedLowXProductBudget δ (2 * R) us) *
      fixedProductLowXBound δ (2 * R) v + C ((us.foldl ConvexRetainedPowers.advance z).advance v)

theorem convexRetainedMarkedOpenWord_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : ConvexRetainedPowers)
    (us : List FixedProductPowers) (v : FixedProductPowers) :
    let P := positionProjection Ω
    let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
    let M (z : ConvexRetainedPowers) :=
      (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z).operator volume
    let final := (us.foldl ConvexRetainedPowers.advance z).advance v
    IsHilbertSchmidt (M z * projectionWord P (us.map letter) * (letter v).operator - M final * P) ∧
      hilbertSchmidtNorm (M z * projectionWord P (us.map letter) * (letter v).operator - M final * P) ≤
        fixedProductMarkGain ε k H * convexRetainedMarkedOpenBudget ε a ha δ T R k z us v *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  let P := positionProjection Ω
  let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
  let M (z : ConvexRetainedPowers) :=
    (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z).operator volume
  let C := convexRetainedMarkedCommutatorConstant ε a ha δ T k
  have hm (z : ConvexRetainedPowers) (u : FixedProductPowers) : M (z.advance u) = M z * (letter u).operator :=
    (convexMarkedRetainedSymbol_mul_letter ε ha hδ hδt hl hR hs hs1 r hr k H z u).symm
  have hmarked (z : ConvexRetainedPowers) :
      IsHilbertSchmidt (M z * P - P * M z) ∧ hilbertSchmidtNorm (M z * P - P * M z) ≤
        fixedProductMarkGain ε k H * C z * Real.sqrt (relativeHeatMass Ω hfinite) :=
    convexMarkedRetainedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT hl hl2
      hs hs1 hp r hr R k hH z
  have hc := convexLowXLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR hs hs1 hp r hr
  have h := projectionPrefix_open_reduction P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (fixedProductMarkGain_pos ε k H).le M ConvexRetainedPowers.advance C (fun _ => Real.sqrt_nonneg _)
    letter us v (fun z u _ => hm z u) (fun z => hm z v) hmarked (fun u _ => hc u) (hc v).1 z
  have hb := (convexLowXPrefix_budgets ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
    ConvexRetainedPowers.advance C z us).2
  dsimp only [prefixOpenHilbertSchmidtBudget, letter] at h
  simp only [hb, convexLowXWord_productBudget, convexLowXLetter_bound] at h
  simpa only [convexRetainedMarkedOpenBudget, C] using h

end HighDimensionalNeumannPolya
