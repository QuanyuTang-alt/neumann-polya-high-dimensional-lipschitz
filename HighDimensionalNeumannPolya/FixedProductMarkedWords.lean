module

public import HighDimensionalNeumannPolya.PrefixProjectionWords
public import HighDimensionalNeumannPolya.FixedProductWordAlgebra
public import HighDimensionalNeumannPolya.SupportedFixedProductTails

/-!
Actual high-X and high-g multipliers in finite projection words.
The distinguished prefix keeps the same smooth mark after every merge.
Its exponential gain appears outside both word error budgets.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

inductive FixedProductMarkKind
  | highX
  | highG

variable {d : ℕ}

def fixedProductMarkedSymbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) (R : ℝ) (z : FixedProductPowers) : BoundedSymbol (Point d) :=
  match k with
  | .highX => frozenFixedProductHighXSymbol ε a ha t l ht hl r hr z.m z.n z.j R
  | .highG => frozenFixedProductHighGSymbol ε a ha t l ht hl r hr z.m z.n z.j R

def fixedProductMarkGain (ε : ℝ≥0) (k : FixedProductMarkKind) (R : ℝ) : ℝ :=
  match k with
  | .highX => Real.exp (-fullWeightExponent ε * R / 8)
  | .highG => Real.exp (-fullWeightExponent ε * R ^ 2 / 16)

def fixedProductMarkConstant (ε : ℝ≥0) (T : ℝ) (k : FixedProductMarkKind) : ℝ :=
  match k with
  | .highX => highXMarkConstant ε T
  | .highG => highGMarkConstant ε

def fixedProductMarkedCommutatorConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind) (z : FixedProductPowers) : ℝ :=
  Real.sqrt (fixedProductTailHeatConstant ε a ha δ T z.m z.n z.j
    (fixedProductMarkConstant ε T k))

theorem fixedProductMarkGain_pos (ε : ℝ≥0) (k : FixedProductMarkKind) (R : ℝ) :
    0 < fixedProductMarkGain ε k R := by
  cases k <;> exact Real.exp_pos _

theorem fixedProductMarkGain_highX_sq (ε : ℝ≥0) (R : ℝ) :
    fixedProductMarkGain ε .highX R ^ 2 = Real.exp (-fullWeightExponent ε * R / 4) := by
  simp only [fixedProductMarkGain, pow_two, ← Real.exp_add]
  congr 1
  ring

theorem fixedProductMarkGain_highG_sq (ε : ℝ≥0) (R : ℝ) :
    fixedProductMarkGain ε .highG R ^ 2 = Real.exp (-fullWeightExponent ε * R ^ 2 / 8) := by
  simp only [fixedProductMarkGain, pow_two, ← Real.exp_add]
  congr 1
  ring

theorem fixedProductMarkedCommutatorConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (k : FixedProductMarkKind) (z : FixedProductPowers) :
    0 ≤ fixedProductMarkedCommutatorConstant ε a ha δ T k z := Real.sqrt_nonneg _

theorem fixedProductMarkedSymbol_supported (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) (R : ℝ) (z : FixedProductPowers) (ξ : Point d)
    (hξ : (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖) :
    (fixedProductMarkedSymbol ε a ha t l ht hl r hr k R z).symbol ξ = 0 := by
  cases k
  · exact supportedPolynomialBoundedSymbol_supported
      (contDiff_physicalHighXCutoff t R (contDiff_physicalFixedProduct ε ha ht hl r hr z.m z.n z.j))
        ((physicalFixedProduct_supported ε ha t l r z.m z.n z.j).highXCutoff R) ξ hξ
  · exact supportedPolynomialBoundedSymbol_supported
      (contDiff_physicalHighGCutoff R (contDiff_physicalFixedProduct ε ha ht hl r hr z.m z.n z.j))
        ((physicalFixedProduct_supported ε ha t l r z.m z.n z.j).highGCutoff R) ξ hξ

theorem fixedProductMarkedSymbol_mul_symbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) (R : ℝ) (z u : FixedProductPowers) (ξ : Point d) :
    (fixedProductMarkedSymbol ε a ha t l ht hl r hr k R z).symbol ξ *
        (fixedProductWordSymbol ε a ha t l ht hl r hr u).symbol ξ =
      (fixedProductMarkedSymbol ε a ha t l ht hl r hr k R (z.combine u)).symbol ξ := by
  cases k <;> simp only [fixedProductMarkedSymbol, fixedProductWordSymbol,
    frozenFixedProductHighXSymbol_symbol, frozenFixedProductHighGSymbol_symbol,
    frozenFixedProductBoundedSymbol_symbol, FixedProductPowers.combine, pow_add,
    Complex.ofReal_mul] <;> ring

theorem fixedProductMarkedSymbol_mul_operator (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) (R : ℝ) (z u : FixedProductPowers) :
    (fixedProductMarkedSymbol ε a ha t l ht hl r hr k R z).operator volume *
        (fixedProductWordSymbol ε a ha t l ht hl r hr u).operator volume =
      (fixedProductMarkedSymbol ε a ha t l ht hl r hr k R (z.combine u)).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  exact fixedProductMarkedSymbol_mul_symbol ε a ha t l ht hl r hr k R z u

theorem fixedProductMarkedSymbol_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {R : ℝ} (hR : 0 ≤ R) (z : FixedProductPowers) :
    IsHilbertSchmidt (positionCommutator Ω
      (fixedProductMarkedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr k R z)) ∧
      hilbertSchmidtNorm (positionCommutator Ω
        (fixedProductMarkedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr k R z)) ≤
          fixedProductMarkGain ε k R *
            fixedProductMarkedCommutatorConstant ε a ha δ T k z *
              Real.sqrt (relativeHeatMass Ω hfinite) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hf := contDiff_physicalFixedProduct ε ha ht hl r hr z.m z.n z.j
  have hs := physicalFixedProduct_supported ε ha t l r z.m z.n z.j
  have hC := fixedProductEnvelopeConstant_nonneg ε ha hδ hT z.m z.n z.j
  have hc := physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr z.m z.n z.j
  have hheat : hilbertSchmidtSq (positionCommutator Ω
      (fixedProductMarkedSymbol ε a ha t l ht hl r hr k R z)) ≤
        ENNReal.ofReal (fixedProductMarkGain ε k R ^ 2 *
          fixedProductTailHeatConstant ε a ha δ T z.m z.n z.j
            (fixedProductMarkConstant ε T k) * relativeHeatMass Ω hfinite) := by
    cases k
    · have h := physicalHighXCutoffCommutator_heat_le Ω hfinite hpos hd hf hs hC hc ht.le htT hp R
      simpa only [fixedProductMarkedSymbol, frozenFixedProductHighXSymbol, fixedProductMarkGain_highX_sq,
        fixedProductMarkConstant, fixedProductTailHeatConstant, relativeHeatMass, mul_assoc] using h
    · have h := physicalHighGCutoffCommutator_heat_le Ω hfinite hpos hd hf hs hC hc ht.le htT hp hR
      simpa only [fixedProductMarkedSymbol, frozenFixedProductHighGSymbol, fixedProductMarkGain_highG_sq,
        fixedProductMarkConstant, fixedProductTailHeatConstant, relativeHeatMass, mul_assoc] using h
  have hCs := fixedProductTailHeatConstant_nonneg ε ha δ T z.m z.n z.j
    (fixedProductMarkConstant ε T k)
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  refine ⟨hheat.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt
    (mul_nonneg (fixedProductMarkGain_pos ε k R).le (Real.sqrt_nonneg _))
  have h := hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (mul_nonneg (sq_nonneg _) hCs) hB) hheat
  simpa only [fixedProductMarkedCommutatorConstant, mul_pow, Real.sq_sqrt hCs, mul_assoc] using h

theorem fixedProductMarkedWord_estimates (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {R : ℝ} (hR : 0 ≤ R)
    (z : FixedProductPowers) (us : List FixedProductPowers) :
    let letter := fixedProductWordLetter ε a ha δ T t l (hδ.trans_le hδt) hl r hr
    let M := (fixedProductMarkedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr k R z).operator volume
    let C := fixedProductMarkedCommutatorConstant ε a ha δ T k
    let P := positionProjection Ω
    IsHilbertSchmidt (projectionPrefixDefect P M (us.map letter)) ∧
      hilbertSchmidtNorm (projectionPrefixDefect P M (us.map letter)) ≤
        fixedProductMarkGain ε k R *
          prefixHilbertSchmidtBudget FixedProductPowers.combine C letter z us *
            Real.sqrt (relativeHeatMass Ω hfinite) ∧
      IsTraceClass (P * M * projectionWord P (us.map letter)) ∧
        ‖operatorTrace (P * M * projectionWord P (us.map letter)) -
          (domainVolume (Ω : Set (Point d)) : ℂ) *
            ∫ ξ, (fixedProductMarkedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr k R z).symbol ξ *
              (us.map (fun u =>
                (fixedProductWordSymbol ε a ha t l (hδ.trans_le hδt) hl r hr u).symbol ξ)).prod‖ ≤
          fixedProductMarkGain ε k R *
            prefixTraceBudget FixedProductPowers.combine C letter z us * relativeHeatMass Ω hfinite := by
  let ht : 0 < t := hδ.trans_le hδt
  let letter := fixedProductWordLetter ε a ha δ T t l ht hl r hr
  let M (z : FixedProductPowers) :=
    (fixedProductMarkedSymbol ε a ha t l ht hl r hr k R z).operator volume
  let C := fixedProductMarkedCommutatorConstant ε a ha δ T k
  let P := positionProjection Ω
  have hmerge (s u : FixedProductPowers) (_hu : u ∈ us) :
      M (s.combine u) = M s * (letter u).operator :=
    (fixedProductMarkedSymbol_mul_operator ε a ha t l ht hl r hr k R s u).symm
  have hmarked (s : FixedProductPowers) : IsHilbertSchmidt (M s * P - P * M s) ∧
      hilbertSchmidtNorm (M s * P - P * M s) ≤
        fixedProductMarkGain ε k R * C s * Real.sqrt (relativeHeatMass Ω hfinite) :=
    fixedProductMarkedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hp r hr k hR s
  have hletters (u : FixedProductPowers) (_hu : u ∈ us) :
      ProjectionLetterControlled P (relativeHeatMass Ω hfinite) (letter u) :=
    fixedProductWordLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hp r hr u
  have hCn := fixedProductMarkedCommutatorConstant_nonneg ε a ha δ T k
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hη := (fixedProductMarkGain_pos ε k R).le
  have hdef := projectionPrefixDefect_estimates P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) hB hη M FixedProductPowers.combine C hCn
      letter us hmerge hmarked hletters z
  let symbols := fixedProductMarkedSymbol ε a ha t l ht hl r hr k R z ::
    us.map (fixedProductWordSymbol ε a ha t l ht hl r hr)
  have hs : ∀ v ∈ symbols, ∀ ξ : Point d,
      (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ → v.symbol ξ = 0 := by
    intro v hv ξ hξ
    rcases List.mem_cons.mp hv with h | h
    · subst v
      exact fixedProductMarkedSymbol_supported ε a ha t l ht hl r hr k R z ξ hξ
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      exact supportedPolynomialBoundedSymbol_supported
        (contDiff_physicalFixedProduct ε ha ht hl r hr s.m s.n s.j)
          (physicalFixedProduct_supported ε ha t l r s.m s.n s.j) ξ hξ
  have hfree := boundedSymbolProduct_position_trace Ω hfinite
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t) symbols (by simp [symbols]) hs
  have he : (boundedSymbolProduct symbols).operator volume =
      M z * projectionFreeProduct (us.map letter) := by
    rw [fixedProductWord_freeProduct]
    exact boundedSymbolMul_operator volume _ _
  have hfreeClass : IsTraceClass (P * (M z * projectionFreeProduct (us.map letter)) * P) := by
    rw [← he]
    exact hfree.1
  have htrace := projectionPrefix_relativeTrace P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) hB hη M FixedProductPowers.combine C hCn
      letter us hmerge hmarked hletters z hfreeClass
  refine ⟨hdef.1, hdef.2.1, htrace.1, ?_⟩
  simpa only [← he, P, hfree.2, symbols, List.map_cons, List.prod_cons,
    List.map_map, Function.comp_def] using htrace.2

end HighDimensionalNeumannPolya
