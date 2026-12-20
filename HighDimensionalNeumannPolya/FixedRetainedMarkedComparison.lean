module

public import HighDimensionalNeumannPolya.MarkedOpenProjectionWords
public import HighDimensionalNeumannPolya.LowXCutoffMultiplier

/-!
The marked relative defect of the actual retained, damped numerator.
All word and damped estimates are derived from the original frequency
symbols. The dimension threshold is uniform over domains and both
cutoff parameters. The coefficient still has polynomial retained-cutoff
growth and a damping norm factor, but retains an exponential high gain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def fixedRetainedMarkedOpenBudget (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (k : FixedProductMarkKind) (z : FixedProductRetainedPowers)
    (us : List FixedProductPowers) (v : FixedProductPowers) : ℝ :=
  let C := fixedRetainedMarkedCommutatorConstant ε a ha δ T k
  (fixedLowXPrefixHilbertSchmidtBudget δ R FixedProductRetainedPowers.advance C z us +
    C (us.foldl FixedProductRetainedPowers.advance z) +
      C z * fixedLowXProductBudget δ R us) * fixedProductLowXBound δ R v +
        C ((us.foldl FixedProductRetainedPowers.advance z).advance v)

def fixedLowXDampedOperatorNormBound (δ R : ℝ) (v w : FixedProductPowers) (τ : ℝ≥0) : ℝ :=
  fixedProductLowXBound δ R v * (2 / (τ : ℝ)) * fixedProductLowXBound δ R w

def fixedRetainedMarkedDefectConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (k : FixedProductMarkKind) (z : FixedProductRetainedPowers)
    (τ : ℝ≥0) : ℝ :=
  fixedRetainedMarkedOpenBudget ε a ha δ T R k z
      [fixedLowXXRootPowers] fixedLowXRootPowers +
    fixedRetainedMarkedOpenBudget ε a ha δ T R k z
      [fixedLowXRootPowers] fixedLowXXRootPowers +
    fixedRetainedMarkedOpenBudget ε a ha δ T R k z
      [fixedLowXRootPowers, fixedLowXSquarePowers] fixedLowXRootPowers +
    fixedRetainedMarkedCommutatorConstant ε a ha δ T k z *
      fixedLowXDampedOperatorNormBound δ R fixedLowXRootPowers fixedLowXRootPowers τ

theorem fixedLowXProductBudget_nonneg {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (us : List FixedProductPowers) : 0 ≤ fixedLowXProductBudget δ R us := by
  induction us with
  | nil => exact zero_le_one
  | cons u us ih => exact mul_nonneg (fixedProductLowXBound_nonneg hδ hR u) ih

theorem fixedLowXPrefixHilbertSchmidtBudget_nonneg {α : Type*} {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (advance : α → FixedProductPowers → α)
    (C : α → ℝ) (hC : ∀ z, 0 ≤ C z) (z : α) (us : List FixedProductPowers) :
    0 ≤ fixedLowXPrefixHilbertSchmidtBudget δ R advance C z us := by
  induction us generalizing z with
  | nil => exact le_rfl
  | cons u us ih =>
    exact add_nonneg (mul_nonneg (mul_nonneg (hC z)
      (fixedProductLowXBound_nonneg hδ hR u)) (fixedLowXProductBudget_nonneg hδ hR us)) (ih _)

theorem fixedRetainedMarkedOpenBudget_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    {δ T R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (k : FixedProductMarkKind)
    (z : FixedProductRetainedPowers) (us : List FixedProductPowers) (v : FixedProductPowers) :
    0 ≤ fixedRetainedMarkedOpenBudget ε a ha δ T R k z us v := by
  unfold fixedRetainedMarkedOpenBudget
  exact add_nonneg (mul_nonneg (add_nonneg (add_nonneg
    (fixedLowXPrefixHilbertSchmidtBudget_nonneg hδ hR _ _ (fun _ => Real.sqrt_nonneg _) z us)
    (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _)
      (fixedLowXProductBudget_nonneg hδ hR us))) (fixedProductLowXBound_nonneg hδ hR v))
    (Real.sqrt_nonneg _)

variable {d : ℕ}

theorem fixedRetainedMarkedOpenWord_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : FixedProductRetainedPowers)
    (us : List FixedProductPowers) (v : FixedProductPowers) :
    let P := positionProjection Ω
    let letter := fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr
    let M (s : FixedProductRetainedPowers) :=
      (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R k H s).operator volume
    let final := (us.foldl FixedProductRetainedPowers.advance z).advance v
    IsHilbertSchmidt (M z * projectionWord P (us.map letter) * (letter v).operator - M final * P) ∧
      hilbertSchmidtNorm
        (M z * projectionWord P (us.map letter) * (letter v).operator - M final * P) ≤
          fixedProductMarkGain ε k H * fixedRetainedMarkedOpenBudget ε a ha δ T R k z us v *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  dsimp only
  let P := positionProjection Ω
  let letter := fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr
  let M (s : FixedProductRetainedPowers) :=
    (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R k H s).operator volume
  let C := fixedRetainedMarkedCommutatorConstant ε a ha δ T k
  have hm (s : FixedProductRetainedPowers) (u : FixedProductPowers) :
      M (s.advance u) = M s * (letter u).operator :=
    (fixedProductMarkedRetainedSymbol_mul_low_operator ε ha hδ hδt hl hR r hr k H s u).symm
  have hmarked (s : FixedProductRetainedPowers) : IsHilbertSchmidt (M s * P - P * M s) ∧
      hilbertSchmidtNorm (M s * P - P * M s) ≤
        fixedProductMarkGain ε k H * C s * Real.sqrt (relativeHeatMass Ω hfinite) :=
    fixedProductMarkedRetainedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hp r hr R k hH s
  have hc := fixedProductLowXLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hp r hr
  have h := projectionPrefix_open_reduction P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (fixedProductMarkGain_pos ε k H).le M FixedProductRetainedPowers.advance C
    (fun _ => Real.sqrt_nonneg _) letter us v (fun s u _ => hm s u) (fun s => hm s v)
    hmarked (fun u _ => hc u) (hc v).1 z
  have hpref := (fixedProductLowXPrefix_budgets ε a ha δ T t l R hδ hδt hl hR r hr
    FixedProductRetainedPowers.advance C z us).2
  have hprod := (fixedProductLowXWord_budgets ε a ha δ T t l R hδ hδt hl hR r hr us).1
  dsimp only [prefixOpenHilbertSchmidtBudget, letter] at h
  simp only [hpref, hprod, fixedProductLowXLetter_bound] at h
  simpa only [fixedRetainedMarkedOpenBudget, C] using h

theorem fixedLowXDampedOperatorNormBound_nonneg {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (v w : FixedProductPowers) (τ : ℝ≥0) :
    0 ≤ fixedLowXDampedOperatorNormBound δ R v w τ :=
  mul_nonneg (mul_nonneg (fixedProductLowXBound_nonneg hδ hR v)
    (div_nonneg (by norm_num) τ.coe_nonneg)) (fixedProductLowXBound_nonneg hδ hR w)

theorem fixedRetainedMarkedDefectConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    {δ T R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (k : FixedProductMarkKind)
    (z : FixedProductRetainedPowers) (τ : ℝ≥0) :
    0 ≤ fixedRetainedMarkedDefectConstant ε a ha δ T R k z τ := by
  unfold fixedRetainedMarkedDefectConstant
  exact add_nonneg (add_nonneg (add_nonneg
    (fixedRetainedMarkedOpenBudget_nonneg ε a ha hδ hR k z _ _)
    (fixedRetainedMarkedOpenBudget_nonneg ε a ha hδ hR k z _ _))
    (fixedRetainedMarkedOpenBudget_nonneg ε a ha hδ hR k z _ _))
    (mul_nonneg (Real.sqrt_nonneg _) (fixedLowXDampedOperatorNormBound_nonneg hδ hR _ _ τ))

theorem norm_fixedProductLowXDampedOperator_le (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    ‖fixedProductLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr v w τ hτ‖ ≤
      fixedLowXDampedOperatorNormBound δ R v w τ := by
  unfold fixedProductLowXDampedOperator fixedLowXDampedOperatorNormBound
  apply (norm_mul_le _ _).trans
  apply mul_le_mul
  · exact (norm_mul_le _ _).trans (mul_le_mul
      (fixedProductLowXSymbol_norm_le ε a ha δ t l R hδ hδt hl hR r hr v)
      (norm_dampedPositionOperator_le Ω hτ) (norm_nonneg _)
      (fixedProductLowXBound_nonneg hδ hR v))
  · exact fixedProductLowXSymbol_norm_le ε a ha δ t l R hδ hδt hl hR r hr w
  · exact norm_nonneg _
  · exact mul_nonneg (fixedProductLowXBound_nonneg hδ hR v) (by positivity)

theorem fixedLowXDampedNumerator_markedDefect_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : FixedProductRetainedPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
    let b := fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr
    let M := (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
      R k H z).operator volume
    IsHilbertSchmidt ((A * P - P * b) * M) ∧
      hilbertSchmidtNorm ((A * P - P * b) * M) ≤
        (fixedProductMarkGain ε k H * fixedRetainedMarkedDefectConstant ε a ha δ T R k z τ +
          Real.sqrt (fixedProductMarkGain ε k H) *
            Real.sqrt (fixedRetainedMarkedDampedSquareConstant ε a ha δ T k
              (z.advance fixedLowXRootPowers) fixedLowXRootPowers)) *
                Real.sqrt (relativeHeatMass Ω hfinite) := by
  let P := positionProjection Ω
  let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
  let b := fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr
  let letter := fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr
  let M (s : FixedProductRetainedPowers) :=
    (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R k H s).operator volume
  let L := fixedProductLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr
    fixedLowXRootPowers fixedLowXRootPowers τ hτ
  let final (us : List FixedProductPowers) (v : FixedProductPowers) :=
    (us.foldl FixedProductRetainedPowers.advance z).advance v
  let D (us : List FixedProductPowers) (v : FixedProductPowers) :=
    M z * projectionWord P (us.map letter) * (letter v).operator - M (final us v) * P
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  have hm (s : FixedProductRetainedPowers) (u : FixedProductPowers) :
      M (s.advance u) = M s * (letter u).operator :=
    (fixedProductMarkedRetainedSymbol_mul_low_operator ε ha hδ hδt hl hR r hr k H s u).symm
  have hword (us : List FixedProductPowers) (v : FixedProductPowers) :
      IsHilbertSchmidt (D us v) ∧ hilbertSchmidtNorm (D us v) ≤
        fixedProductMarkGain ε k H * fixedRetainedMarkedOpenBudget ε a ha δ T R k z us v *
          Real.sqrt (relativeHeatMass Ω hfinite) :=
    fixedRetainedMarkedOpenWord_bound Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hR hp0 r hr k hH z us v
  have h₁ := hword [fixedLowXXRootPowers] fixedLowXRootPowers
  have h₂ := hword [fixedLowXRootPowers] fixedLowXXRootPowers
  have h₃ := hword [fixedLowXRootPowers, fixedLowXSquarePowers] fixedLowXRootPowers
  have hcomm := fixedProductMarkedRetainedSymbol_commutator_control Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hp0 r hr R k hH z
  have hML := fixedProductMarkedRetained_lowXDamped_hilbertSchmidt_bound Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hp r hr k hH z fixedLowXRootPowers fixedLowXRootPowers τ hτ
  have hLP : IsHilbertSchmidt (M z * P * L) := by
    have he : M z * P * L = (M z * P - P * M z) * L + P * (M z * L) := by
      simp only [sub_mul, mul_assoc, sub_add_cancel]
    rw [he]
    exact (hcomm.1.comp_right L).add (hML.1.comp_left P)
  have hnLP : hilbertSchmidtNorm (M z * P * L) ≤
      (fixedProductMarkGain ε k H * fixedRetainedMarkedCommutatorConstant ε a ha δ T k z *
          fixedLowXDampedOperatorNormBound δ R fixedLowXRootPowers fixedLowXRootPowers τ +
        Real.sqrt (fixedProductMarkGain ε k H) *
          Real.sqrt (fixedRetainedMarkedDampedSquareConstant ε a ha δ T k
            (z.advance fixedLowXRootPowers) fixedLowXRootPowers)) *
              Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [show M z * P * L = (M z * P - P * M z) * L + P * (M z * L) from by
      simp only [sub_mul, mul_assoc, sub_add_cancel]]
    apply (hilbertSchmidtNorm_add_le (hcomm.1.comp_right L) (hML.1.comp_left P)).trans
    have hn₁ := (hilbertSchmidtNorm_comp_right_le hcomm.1 L).trans (mul_le_mul
      (norm_fixedProductLowXDampedOperator_le Ω ε ha hδ hδt hl hR r hr
        fixedLowXRootPowers fixedLowXRootPowers τ hτ)
      hcomm.2 (hilbertSchmidtNorm_nonneg _)
      (fixedLowXDampedOperatorNormBound_nonneg hδ hR _ _ τ))
    have hn₂ := (hilbertSchmidtNorm_mul_contraction_left hML.1 (norm_positionProjection_le Ω)).trans
      hML.2
    exact (add_le_add hn₁ hn₂).trans_eq (by ring)
  have he : M z * (P * A - b * P) =
      D [fixedLowXXRootPowers] fixedLowXRootPowers +
        D [fixedLowXRootPowers] fixedLowXXRootPowers -
          D [fixedLowXRootPowers, fixedLowXSquarePowers] fixedLowXRootPowers + M z * P * L := by
    simp only [D, final, List.foldl_cons, List.foldl_nil, hm, List.map_cons, List.map_nil,
      projectionWord, mul_assoc]
    dsimp only [A, b, fixedLowXDampedNumerator, fixedLowXReference,
      threeWeightNumerator, threeWeightReference, letter, L,
      fixedProductLowXLetter, symbolProjectionLetter]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]
    noncomm_ring
  have hleft : IsHilbertSchmidt (M z * (P * A - b * P)) := by
    rw [he]
    exact ((h₁.1.add h₂.1).sub h₃.1).add hLP
  have hnleft : hilbertSchmidtNorm (M z * (P * A - b * P)) ≤
      (fixedProductMarkGain ε k H * fixedRetainedMarkedDefectConstant ε a ha δ T R k z τ +
        Real.sqrt (fixedProductMarkGain ε k H) *
          Real.sqrt (fixedRetainedMarkedDampedSquareConstant ε a ha δ T k
            (z.advance fixedLowXRootPowers) fixedLowXRootPowers)) *
              Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [he]
    apply ((hilbertSchmidtNorm_add_le ((h₁.1.add h₂.1).sub h₃.1) hLP).trans
      (add_le_add ((hilbertSchmidtNorm_sub_le (h₁.1.add h₂.1) h₃.1).trans
        (add_le_add (hilbertSchmidtNorm_add_le h₁.1 h₂.1) le_rfl)) le_rfl)).trans
    exact (add_le_add (add_le_add (add_le_add h₁.2 h₂.2) h₃.2) hnLP).trans_eq
      (by unfold fixedRetainedMarkedDefectConstant; ring)
  have hsM : IsSelfAdjoint (M z) := BoundedSymbol.operator_selfAdjoint _ volume
    (fun _ => Complex.conj_ofReal _)
  have hsA : IsSelfAdjoint A :=
    fixedLowXDampedNumerator_selfAdjoint Ω ε ha hδ hδt hl hR r hr τ hτ
  have hsb : IsSelfAdjoint b := fixedLowXReference_selfAdjoint ε ha hδ hδt hl hR r hr
  have hsP : IsSelfAdjoint P := positionProjection_selfAdjoint Ω
  have hadj : ((A * P - P * b) * M z).adjoint = M z * (P * A - b * P) := by
    change ((A.comp P - P.comp b).comp (M z)).adjoint = _
    simp only [ContinuousLinearMap.adjoint_comp,
      map_sub, hsM.adjoint_eq, hsA.adjoint_eq, hsb.adjoint_eq, hsP.adjoint_eq]
    rfl
  dsimp only
  refine ⟨?_, ?_⟩
  · simpa only [← hadj, ContinuousLinearMap.adjoint_adjoint] using hleft.adjoint
  · simpa only [← hadj, hilbertSchmidtNorm_adjoint] using hnleft

theorem uniform_fixedLowXDampedNumerator_markedDefect (ε : ℝ≥0)
    {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ R : ℝ, ∀ hR : 0 ≤ R, ∀ r : Point d,
            ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ∀ k : FixedProductMarkKind, ∀ H : ℝ, 0 ≤ H →
                ∀ z : FixedProductRetainedPowers, ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                let P := positionProjection Ω
                let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
                let b := fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr
                let M := (fixedProductMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
                  R k H z).operator volume
                IsHilbertSchmidt ((A * P - P * b) * M) ∧
                  hilbertSchmidtNorm ((A * P - P * b) * M) ≤
                    (fixedProductMarkGain ε k H *
                        fixedRetainedMarkedDefectConstant ε a ha δ T R k z τ +
                      Real.sqrt (fixedProductMarkGain ε k H) *
                        Real.sqrt (fixedRetainedMarkedDampedSquareConstant ε a ha δ T k
                          (z.advance fixedLowXRootPowers) fixedLowXRootPowers)) *
                            Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR r hr k H hH z τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  exact fixedLowXDampedNumerator_markedDefect_control Ω hfinite hpos hd4 ε
    ha hδ hδt htT hl hl2 hR hp r hr k hH z τ hτ

end HighDimensionalNeumannPolya
