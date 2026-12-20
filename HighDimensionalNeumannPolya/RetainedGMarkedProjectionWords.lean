module

public import HighDimensionalNeumannPolya.RetainedGProjectionControl

/-!
Actual marked projection words with arbitrary merged cutoff powers.
The scalar budgets contain neither dimension, domain, nor angular cutoff
threshold. The high-g mark multiplies every relative-trace error.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def retainedGProductBudget (δ R : ℝ) : List PositiveRetainedGPowers → ℝ
  | [] => 1
  | z :: zs => fixedProductLowXBound δ R z.powers.retained.powers * retainedGProductBudget δ R zs

def retainedGPrefixTraceBudget (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T R : ℝ) :
    RetainedGPowers → List PositiveRetainedGPowers → ℝ
  | _, [] => 0
  | z, u :: us => retainedGMarkedCommutatorConstant ε a ha δ T z *
      retainedGCommutatorConstant ε a ha δ T u.powers * retainedGProductBudget δ R us +
        retainedGPrefixTraceBudget ε a ha δ T R (z.advance u) us

def retainedGPrefixHilbertSchmidtBudget (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T R : ℝ) :
    RetainedGPowers → List PositiveRetainedGPowers → ℝ
  | _, [] => 0
  | z, u :: us => retainedGMarkedCommutatorConstant ε a ha δ T z *
      fixedProductLowXBound δ R u.powers.retained.powers * retainedGProductBudget δ R us +
        retainedGPrefixHilbertSchmidtBudget ε a ha δ T R (z.advance u) us

theorem retainedGProductBudget_nonneg {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (us : List PositiveRetainedGPowers) : 0 ≤ retainedGProductBudget δ R us := by
  induction us with
  | nil => norm_num [retainedGProductBudget]
  | cons u us ih =>
    exact mul_nonneg (fixedProductLowXBound_nonneg hδ hR _) ih

variable {d : ℕ}

theorem retainedGPrefix_budgets (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (T G : ℝ)
    (z : RetainedGPowers) (us : List PositiveRetainedGPowers) :
    let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
    let C := retainedGMarkedCommutatorConstant ε a ha δ T
    projectionProductBudget (us.map letter) = retainedGProductBudget δ R us ∧
      prefixTraceBudget RetainedGPowers.advance C letter z us =
        retainedGPrefixTraceBudget ε a ha δ T R z us ∧
      prefixHilbertSchmidtBudget RetainedGPowers.advance C letter z us =
        retainedGPrefixHilbertSchmidtBudget ε a ha δ T R z us := by
  induction us generalizing z with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons u us ih =>
    dsimp only at ih ⊢
    simp only [List.map_cons, projectionProductBudget, prefixTraceBudget,
      prefixHilbertSchmidtBudget, retainedGProductBudget, retainedGPrefixTraceBudget,
      retainedGPrefixHilbertSchmidtBudget, retainedGProjectionLetter_bound,
      retainedGProjectionLetter_commutatorBound, (ih z).1, (ih (z.advance u)).2.1,
      (ih (z.advance u)).2.2]
    trivial

theorem retainedGProjectionWord_freeProduct (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (T G : ℝ)
    (us : List PositiveRetainedGPowers) :
    projectionFreeProduct (us.map (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G)) =
      (boundedSymbolProduct (us.map (fun u =>
        retainedGPowerSymbol ε ha hδ hδt hl hR r hr G u.powers u.positiveCutoff))).operator
          volume := by
  induction us with
  | nil => exact (boundedSymbolOne_operator volume).symm
  | cons u us ih =>
    simp only [List.map_cons, projectionFreeProduct, retainedGProjectionLetter,
      symbolProjectionLetter, boundedSymbolProduct, boundedSymbolMul_operator]
    rw [ih]

def RetainedGMarkedProjectionWordBound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (T G H : ℝ)
    (z : RetainedGPowers) (us : List PositiveRetainedGPowers) : Prop :=
  let P := positionProjection Ω
  let m := retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z
  let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
  let Y := P * m.operator volume * projectionWord P (us.map letter)
  let U := m.operator volume * projectionFreeProduct (us.map letter)
  let K := retainedGPrefixHilbertSchmidtBudget ε a ha δ T R z us +
    retainedGMarkedCommutatorConstant ε a ha δ T (us.foldl RetainedGPowers.advance z)
  IsTraceClass Y ∧
    ‖operatorTrace Y - (domainVolume (Ω : Set (Point d)) : ℂ) *
      ∫ ξ, m.symbol ξ * (us.map (fun u =>
        (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G u.powers u.positiveCutoff).symbol ξ)).prod‖ ≤
      fixedProductMarkGain ε .highG H * retainedGPrefixTraceBudget ε a ha δ T R z us *
        relativeHeatMass Ω hfinite ∧
    IsHilbertSchmidt (Y - U * P) ∧ IsHilbertSchmidt (Y - P * U) ∧
      hilbertSchmidtNorm (Y - U * P) ≤ fixedProductMarkGain ε .highG H * K *
        Real.sqrt (relativeHeatMass Ω hfinite) ∧
      hilbertSchmidtNorm (Y - P * U) ≤ fixedProductMarkGain ε .highG H * K *
        Real.sqrt (relativeHeatMass Ω hfinite)

theorem retainedGMarkedProjectionWord_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) {H : ℝ} (hH : 0 ≤ H) (z : RetainedGPowers)
    (us : List PositiveRetainedGPowers) :
    RetainedGMarkedProjectionWordBound Ω hfinite ε ha hδ hδt hl hR r hr T G H z us := by
  let P := positionProjection Ω
  let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
  let M (s : RetainedGPowers) :=
    (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H s).operator volume
  let C := retainedGMarkedCommutatorConstant ε a ha δ T
  have hmerge (s : RetainedGPowers) (u : PositiveRetainedGPowers) (_hu : u ∈ us) :
      M (s.advance u) = M s * (letter u).operator :=
    retainedGMarkedSymbol_operator_mul ε ha hδ hδt hl hR r hr G H s u.powers u.positiveCutoff
  have hmarked (s : RetainedGPowers) : IsHilbertSchmidt (M s * P - P * M s) ∧
      hilbertSchmidtNorm (M s * P - P * M s) ≤
        fixedProductMarkGain ε .highG H * C s * Real.sqrt (relativeHeatMass Ω hfinite) :=
    retainedGMarkedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hp
      r hr R G hH s
  have hc (u : PositiveRetainedGPowers) (_hu : u ∈ us) :
      ProjectionLetterControlled P (relativeHeatMass Ω hfinite) (letter u) :=
    retainedGProjectionLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR hp r hr G u
  have hCn (s : RetainedGPowers) : 0 ≤ C s := Real.sqrt_nonneg _
  let symbols := retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z ::
    us.map (fun u => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G u.powers u.positiveCutoff)
  have hs : ∀ v ∈ symbols, ∀ ξ : Point d,
      (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ → v.symbol ξ = 0 := by
    intro v hv ξ hξ
    rcases List.mem_cons.mp hv with h | h
    · subst v
      exact supportedPolynomialBoundedSymbol_supported
        (contDiff_physicalHighGCutoff H
          (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G z))
        ((physicalRetainedGPower_supported ε ha t l r R G z).highGCutoff H) ξ hξ
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
      change (physicalRealSymbol (physicalRetainedGPower ε a t l r R G u.powers) ξ : ℂ) = 0
      exact supportedPolynomialBoundedSymbol_supported
        (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G u.powers)
        (physicalRetainedGPower_supported ε ha t l r R G u.powers) ξ hξ
  have hfree := boundedSymbolProduct_position_trace Ω hfinite
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t) symbols (by simp [symbols]) hs
  have he : (boundedSymbolProduct symbols).operator volume =
      M z * projectionFreeProduct (us.map letter) := by
    rw [retainedGProjectionWord_freeProduct ε ha hδ hδt hl hR r hr T G us]
    exact boundedSymbolMul_operator volume _ _
  have hfreeClass : IsTraceClass (P * (M z * projectionFreeProduct (us.map letter)) * P) := by
    rw [← he]
    exact hfree.1
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hη := (fixedProductMarkGain_pos ε .highG H).le
  have htrace := projectionPrefix_relativeTrace P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) hB hη M RetainedGPowers.advance C hCn letter us
    hmerge hmarked hc z hfreeClass
  have hred := projectionPrefix_reduction P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) hB hη M RetainedGPowers.advance C hCn letter us
    hmerge hmarked hc z
  have hbudgets := retainedGPrefix_budgets ε ha hδ hδt hl hR r hr T G z us
  dsimp only at hbudgets
  dsimp only [RetainedGMarkedProjectionWordBound]
  refine ⟨htrace.1, ?_, hred.1, hred.2.1, ?_, ?_⟩
  · simpa only [← he, P, hfree.2, symbols, List.map_cons, List.prod_cons,
      List.map_map, Function.comp_def, letter, M, C, hbudgets.2.1] using htrace.2
  · simpa only [letter, P, M, C, hbudgets.2.2] using hred.2.2.1
  · simpa only [letter, P, M, C, hbudgets.2.2] using hred.2.2.2

theorem uniform_retainedGMarkedProjectionWords (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ R : ℝ, ∀ hR : 0 ≤ R, ∀ r : Point d,
            ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ∀ G H : ℝ, 0 ≤ H → ∀ z : RetainedGPowers, ∀ us : List PositiveRetainedGPowers,
                RetainedGMarkedProjectionWordBound Ω hfinite ε ha hδ hδt hl hR r hr T G H z us := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR r hr G H hH z us
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (hδ.le.trans hδt)]
    linarith only [hD, hDd, htT]
  exact retainedGMarkedProjectionWord_bound Ω hfinite hpos hd4 ε ha hδ hδt htT hl hl2 hR
    hp r hr G hH z us

end HighDimensionalNeumannPolya
