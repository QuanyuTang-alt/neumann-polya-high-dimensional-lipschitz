module

public import HighDimensionalNeumannPolya.PhysicalRetainedPowers
public import HighDimensionalNeumannPolya.PrefixMixedTrace

/-!
Marked words on retained-X support. The actual prefix keeps every
cutoff power and every error retains the high-endpoint gain. The scalar
budgets have no dimension, domain or high-endpoint argument.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {α : Type*}

def fixedLowXPrefixTraceBudget (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (advance : α → FixedProductPowers → α) (C : α → ℝ) :
    α → List FixedProductPowers → ℝ
  | _, [] => 0
  | z, u :: us => C z * fixedProductLowXCommutatorConstant ε a ha δ T u *
      fixedLowXProductBudget δ R us +
        fixedLowXPrefixTraceBudget ε a ha δ T R advance C (advance z u) us

def fixedLowXPrefixHilbertSchmidtBudget (δ R : ℝ)
    (advance : α → FixedProductPowers → α) (C : α → ℝ) :
    α → List FixedProductPowers → ℝ
  | _, [] => 0
  | z, u :: us => C z * fixedProductLowXBound δ R u * fixedLowXProductBudget δ R us +
      fixedLowXPrefixHilbertSchmidtBudget δ R advance C (advance z u) us

variable {d : ℕ}

theorem fixedProductLowXPrefix_budgets (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T t l R : ℝ) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (advance : α → FixedProductPowers → α) (C : α → ℝ) (z : α)
    (us : List FixedProductPowers) :
    let letter := fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr
    prefixTraceBudget advance C letter z us =
      fixedLowXPrefixTraceBudget ε a ha δ T R advance C z us ∧
      prefixHilbertSchmidtBudget advance C letter z us =
        fixedLowXPrefixHilbertSchmidtBudget δ R advance C z us := by
  induction us generalizing z with
  | nil => exact ⟨rfl, rfl⟩
  | cons u us ih =>
    have hprod := (fixedProductLowXWord_budgets ε a ha δ T t l R hδ hδt hl hR r hr us).1
    dsimp only at hprod ⊢
    simp only [prefixTraceBudget, prefixHilbertSchmidtBudget,
      fixedLowXPrefixTraceBudget, fixedLowXPrefixHilbertSchmidtBudget,
      fixedProductLowXLetter_bound, fixedProductLowXLetter_commutatorBound,
      hprod, (ih (advance z u)).1, (ih (advance z u)).2]
    trivial

def FixedRetainedMarkedWordBound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T t l R : ℝ) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) (H : ℝ) (z : FixedProductRetainedPowers)
    (us : List FixedProductPowers) : Prop :=
  let P := positionProjection Ω
  let m := fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R k H z
  let letter := fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr
  let C := fixedRetainedMarkedCommutatorConstant ε a ha δ T k
  let η := fixedProductMarkGain ε k H
  let Y := P * m.operator volume * projectionWord P (us.map letter)
  let U := m.operator volume * projectionFreeProduct (us.map letter)
  let K := fixedLowXPrefixHilbertSchmidtBudget δ R FixedProductRetainedPowers.advance C z us +
    C (us.foldl FixedProductRetainedPowers.advance z)
  IsTraceClass Y ∧
    ‖operatorTrace Y - (domainVolume (Ω : Set (Point d)) : ℂ) *
      ∫ ξ, m.symbol ξ *
        (us.map (fun u => (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr u).symbol ξ)).prod‖ ≤
      η * fixedLowXPrefixTraceBudget ε a ha δ T R FixedProductRetainedPowers.advance C z us *
        relativeHeatMass Ω hfinite ∧
    IsHilbertSchmidt (Y - U * P) ∧ IsHilbertSchmidt (Y - P * U) ∧
      hilbertSchmidtNorm (Y - U * P) ≤ η * K * Real.sqrt (relativeHeatMass Ω hfinite) ∧
        hilbertSchmidtNorm (Y - P * U) ≤ η * K * Real.sqrt (relativeHeatMass Ω hfinite)

theorem fixedRetainedMarkedWord_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : FixedProductRetainedPowers)
    (us : List FixedProductPowers) :
    FixedRetainedMarkedWordBound Ω hfinite ε a ha δ T t l R hδ hδt hl hR r hr k H z us := by
  let ht : 0 < t := hδ.trans_le hδt
  let P := positionProjection Ω
  let letter := fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr
  let M (s : FixedProductRetainedPowers) :=
    (fixedProductMarkedRetainedSymbol ε a ha t l ht hl r hr R k H s).operator volume
  let C := fixedRetainedMarkedCommutatorConstant ε a ha δ T k
  let advance := FixedProductRetainedPowers.advance
  have hmerge (s : FixedProductRetainedPowers) (u : FixedProductPowers) (_hu : u ∈ us) :
      M (advance s u) = M s * (letter u).operator :=
    (fixedProductMarkedRetainedSymbol_mul_low_operator ε ha hδ hδt hl hR r hr k H s u).symm
  have hmarked (s : FixedProductRetainedPowers) : IsHilbertSchmidt (M s * P - P * M s) ∧
      hilbertSchmidtNorm (M s * P - P * M s) ≤
        fixedProductMarkGain ε k H * C s * Real.sqrt (relativeHeatMass Ω hfinite) :=
    fixedProductMarkedRetainedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hp r hr R k hH s
  have hc (u : FixedProductPowers) (_hu : u ∈ us) :
      ProjectionLetterControlled P (relativeHeatMass Ω hfinite) (letter u) :=
    fixedProductLowXLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR hp r hr u
  have hCn (s : FixedProductRetainedPowers) : 0 ≤ C s := Real.sqrt_nonneg _
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hη := (fixedProductMarkGain_pos ε k H).le
  let symbols := fixedProductMarkedRetainedSymbol ε a ha t l ht hl r hr R k H z ::
    us.map (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr)
  have hs : ∀ v ∈ symbols, ∀ ξ : Point d,
      (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ → v.symbol ξ = 0 := by
    intro v hv ξ hξ
    rcases List.mem_cons.mp hv with h | h
    · subst v
      exact supportedPolynomialBoundedSymbol_supported
        (contDiff_physicalMarkedRetainedProduct ε ha ht hl r hr R k H z)
        (physicalMarkedRetainedProduct_supported ε ha t l r R k H z) ξ hξ
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
      exact supportedPolynomialBoundedSymbol_supported
        (contDiff_physicalLowXCutoff t R (contDiff_physicalFixedProduct ε ha ht hl r hr _ _ _))
        ((physicalFixedProduct_supported ε ha t l r _ _ _).lowXCutoff R) ξ hξ
  have hfree := boundedSymbolProduct_position_trace Ω hfinite
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t) symbols (by simp [symbols]) hs
  have he : (boundedSymbolProduct symbols).operator volume =
      M z * projectionFreeProduct (us.map letter) := by
    rw [fixedProductLowXWord_freeProduct]
    exact boundedSymbolMul_operator volume _ _
  have hfreeClass : IsTraceClass (P * (M z * projectionFreeProduct (us.map letter)) * P) := by
    rw [← he]
    exact hfree.1
  have htrace := projectionPrefix_relativeTrace P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) hB hη M advance C hCn letter us hmerge hmarked hc z hfreeClass
  have hred := projectionPrefix_reduction P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) hB hη M advance C hCn letter us hmerge hmarked hc z
  have hbudgets := fixedProductLowXPrefix_budgets ε a ha δ T t l R hδ hδt hl hR r hr
    advance C z us
  dsimp only at hbudgets
  dsimp only [FixedRetainedMarkedWordBound]
  refine ⟨htrace.1, ?_, hred.1, hred.2.1, ?_, ?_⟩
  · simpa only [← he, P, hfree.2, symbols, List.map_cons, List.prod_cons,
      List.map_map, Function.comp_def, letter, hbudgets.1, advance] using htrace.2
  · simpa only [letter, hbudgets.2, advance] using hred.2.2.1
  · simpa only [letter, hbudgets.2, advance] using hred.2.2.2

theorem uniform_fixedRetainedMarkedWords (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (_hδT : δ ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ R : ℝ, ∀ hR : 0 ≤ R, ∀ r : Point d,
            ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            ∀ k : FixedProductMarkKind, ∀ H : ℝ, 0 ≤ H →
              ∀ z : FixedProductRetainedPowers, ∀ us : List FixedProductPowers,
                FixedRetainedMarkedWordBound Ω hfinite ε a ha δ T t l R hδ hδt hl hR r hr k H z us := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (4 * (T + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨max D₀ 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR r hr k H hH z us
  have hd4 : 4 ≤ d := (le_max_right D₀ 4).trans hd
  have hDd : (D₀ : ℝ) ≤ d := by exact_mod_cast (le_max_left D₀ 4).trans hd
  have hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (hδ.le.trans hδt)]
    linarith only [hD₀, hDd, htT]
  exact fixedRetainedMarkedWord_bound Ω hfinite hpos hd4 ε ha hδ hδt htT
    hl hl2 hR hp r hr k hH z us

end HighDimensionalNeumannPolya
