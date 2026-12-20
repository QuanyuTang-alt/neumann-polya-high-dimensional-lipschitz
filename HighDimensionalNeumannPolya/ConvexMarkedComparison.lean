module

public import HighDimensionalNeumannPolya.ConvexMarkedProfiles
public import HighDimensionalNeumannPolya.FixedRetainedMarkedComparison

/-!
The marked defect of the actual convex damped numerator.
Three open projection words and the supported damped profile provide
the estimate, uniformly in the interpolation parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def convexRetainedMarkedDefectConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (k : FixedProductMarkKind) (z : ConvexRetainedPowers)
    (τ : ℝ≥0) : ℝ :=
  convexRetainedMarkedOpenBudget ε a ha δ T R k z
      [fixedLowXXRootPowers] fixedLowXRootPowers +
    convexRetainedMarkedOpenBudget ε a ha δ T R k z
      [fixedLowXRootPowers] fixedLowXXRootPowers +
    convexRetainedMarkedOpenBudget ε a ha δ T R k z
      [fixedLowXRootPowers, fixedLowXSquarePowers] fixedLowXRootPowers +
    convexRetainedMarkedCommutatorConstant ε a ha δ T k z *
      fixedLowXDampedOperatorNormBound δ (2 * R) fixedLowXRootPowers fixedLowXRootPowers τ

theorem convexRetainedMarkedOpenBudget_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    {δ T R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (k : FixedProductMarkKind)
    (z : ConvexRetainedPowers) (us : List FixedProductPowers) (v : FixedProductPowers) :
    0 ≤ convexRetainedMarkedOpenBudget ε a ha δ T R k z us v := by
  have h2R : 0 ≤ 2 * R := by positivity
  unfold convexRetainedMarkedOpenBudget
  exact add_nonneg (mul_nonneg (add_nonneg (add_nonneg
    (fixedLowXPrefixHilbertSchmidtBudget_nonneg hδ h2R _ _ (fun _ => Real.sqrt_nonneg _) z us)
    (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _)
      (fixedLowXProductBudget_nonneg hδ h2R us))) (fixedProductLowXBound_nonneg hδ h2R v))
    (Real.sqrt_nonneg _)

theorem convexRetainedMarkedDefectConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    {δ T R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (k : FixedProductMarkKind)
    (z : ConvexRetainedPowers) (τ : ℝ≥0) :
    0 ≤ convexRetainedMarkedDefectConstant ε a ha δ T R k z τ := by
  unfold convexRetainedMarkedDefectConstant
  exact add_nonneg (add_nonneg (add_nonneg
    (convexRetainedMarkedOpenBudget_nonneg ε a ha hδ hR k z _ _)
    (convexRetainedMarkedOpenBudget_nonneg ε a ha hδ hR k z _ _))
    (convexRetainedMarkedOpenBudget_nonneg ε a ha hδ hR k z _ _))
    (mul_nonneg (Real.sqrt_nonneg _)
      (fixedLowXDampedOperatorNormBound_nonneg hδ (by positivity) _ _ τ))

variable {d : ℕ}

theorem norm_convexLowXDampedOperator_le (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R s : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    ‖convexLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr v w τ hτ s‖ ≤
      fixedLowXDampedOperatorNormBound δ (2 * R) v w τ := by
  have hn (u : FixedProductPowers) :
      ‖convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr u s‖ ≤
        fixedProductLowXBound δ (2 * R) u := by
    rw [← convexLowXOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr u]
    exact convexRetainedSymbol_norm_le ε ha hδ hδt hl hR hs hs1 r hr _ (by norm_num)
  unfold convexLowXDampedOperator fixedLowXDampedOperatorNormBound
  apply (norm_mul_le _ _).trans
  apply mul_le_mul
  · exact (norm_mul_le _ _).trans (mul_le_mul (hn v)
      (norm_dampedPositionOperator_le Ω hτ) (norm_nonneg _)
      (fixedProductLowXBound_nonneg hδ (by positivity) v))
  · exact hn w
  · exact norm_nonneg _
  · exact mul_nonneg (fixedProductLowXBound_nonneg hδ (by positivity) v) (by positivity)

theorem convexDampedNumerator_markedDefect_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : ConvexRetainedPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    let M := (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
      R s k H z).operator volume
    IsHilbertSchmidt ((A * P - P * b) * M) ∧
      hilbertSchmidtNorm ((A * P - P * b) * M) ≤
        (fixedProductMarkGain ε k H * convexRetainedMarkedDefectConstant ε a ha δ T R k z τ +
          Real.sqrt (fixedProductMarkGain ε k H) *
            Real.sqrt (convexRetainedMarkedDampedSquareConstant ε a ha δ T k
              (z.advance fixedLowXRootPowers) fixedLowXRootPowers)) *
                Real.sqrt (relativeHeatMass Ω hfinite) := by
  let P := positionProjection Ω
  let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s
  let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
  let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
  let M (v : ConvexRetainedPowers) :=
    (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H v).operator volume
  let L := convexLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr
    fixedLowXRootPowers fixedLowXRootPowers τ hτ s
  let final (us : List FixedProductPowers) (v : FixedProductPowers) :=
    (us.foldl ConvexRetainedPowers.advance z).advance v
  let D (us : List FixedProductPowers) (v : FixedProductPowers) :=
    M z * projectionWord P (us.map letter) * (letter v).operator - M (final us v) * P
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  have hm (v : ConvexRetainedPowers) (u : FixedProductPowers) :
      M (v.advance u) = M v * (letter u).operator :=
    (convexMarkedRetainedSymbol_mul_letter ε ha hδ hδt hl hR hs hs1 r hr k H v u).symm
  have hword (us : List FixedProductPowers) (v : FixedProductPowers) :
      IsHilbertSchmidt (D us v) ∧ hilbertSchmidtNorm (D us v) ≤
        fixedProductMarkGain ε k H * convexRetainedMarkedOpenBudget ε a ha δ T R k z us v *
          Real.sqrt (relativeHeatMass Ω hfinite) :=
    convexRetainedMarkedOpenWord_bound Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hR hs hs1 hp0 r hr k hH z us v
  have h₁ := hword [fixedLowXXRootPowers] fixedLowXRootPowers
  have h₂ := hword [fixedLowXRootPowers] fixedLowXXRootPowers
  have h₃ := hword [fixedLowXRootPowers, fixedLowXSquarePowers] fixedLowXRootPowers
  have hcomm := convexMarkedRetainedSymbol_commutator_control Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hs hs1 hp0 r hr R k hH z
  have hML := convexMarkedRetained_damped_hilbertSchmidt_bound Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hs hs1 hp r hr k hH z
      fixedLowXRootPowers fixedLowXRootPowers τ hτ
  have hLP : IsHilbertSchmidt (M z * P * L) := by
    rw [show M z * P * L = (M z * P - P * M z) * L + P * (M z * L) from by
      simp only [sub_mul, mul_assoc, sub_add_cancel]]
    exact (hcomm.1.comp_right L).add (hML.1.comp_left P)
  have hnLP : hilbertSchmidtNorm (M z * P * L) ≤
      (fixedProductMarkGain ε k H * convexRetainedMarkedCommutatorConstant ε a ha δ T k z *
          fixedLowXDampedOperatorNormBound δ (2 * R) fixedLowXRootPowers fixedLowXRootPowers τ +
        Real.sqrt (fixedProductMarkGain ε k H) *
          Real.sqrt (convexRetainedMarkedDampedSquareConstant ε a ha δ T k
            (z.advance fixedLowXRootPowers) fixedLowXRootPowers)) *
              Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [show M z * P * L = (M z * P - P * M z) * L + P * (M z * L) from by
      simp only [sub_mul, mul_assoc, sub_add_cancel]]
    apply (hilbertSchmidtNorm_add_le (hcomm.1.comp_right L) (hML.1.comp_left P)).trans
    have hn₁ := (hilbertSchmidtNorm_comp_right_le hcomm.1 L).trans (mul_le_mul
      (norm_convexLowXDampedOperator_le Ω ε ha hδ hδt hl hR hs hs1 r hr
        fixedLowXRootPowers fixedLowXRootPowers τ hτ)
      hcomm.2 (hilbertSchmidtNorm_nonneg _)
      (fixedLowXDampedOperatorNormBound_nonneg hδ (by positivity) _ _ τ))
    have hn₂ := (hilbertSchmidtNorm_mul_contraction_left hML.1 (norm_positionProjection_le Ω)).trans
      hML.2
    exact (add_le_add hn₁ hn₂).trans_eq (by ring)
  have he : M z * (P * A - b * P) =
      D [fixedLowXXRootPowers] fixedLowXRootPowers +
        D [fixedLowXRootPowers] fixedLowXXRootPowers -
          D [fixedLowXRootPowers, fixedLowXSquarePowers] fixedLowXRootPowers + M z * P * L := by
    simp only [D, final, List.foldl_cons, List.foldl_nil, hm, List.map_cons, List.map_nil,
      projectionWord, mul_assoc]
    dsimp only [A, b, convexDampedNumerator, convexReference,
      threeWeightNumerator, threeWeightReference, letter, L,
      convexLowXDampedOperator, convexLowXLetter, symbolProjectionLetter]
    simp only [convexLowXOperator_symbol, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]
    noncomm_ring
  have hleft : IsHilbertSchmidt (M z * (P * A - b * P)) := by
    rw [he]
    exact ((h₁.1.add h₂.1).sub h₃.1).add hLP
  have hnleft : hilbertSchmidtNorm (M z * (P * A - b * P)) ≤
      (fixedProductMarkGain ε k H * convexRetainedMarkedDefectConstant ε a ha δ T R k z τ +
        Real.sqrt (fixedProductMarkGain ε k H) *
          Real.sqrt (convexRetainedMarkedDampedSquareConstant ε a ha δ T k
            (z.advance fixedLowXRootPowers) fixedLowXRootPowers)) *
              Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [he]
    apply ((hilbertSchmidtNorm_add_le ((h₁.1.add h₂.1).sub h₃.1) hLP).trans
      (add_le_add ((hilbertSchmidtNorm_sub_le (h₁.1.add h₂.1) h₃.1).trans
        (add_le_add (hilbertSchmidtNorm_add_le h₁.1 h₂.1) le_rfl)) le_rfl)).trans
    exact (add_le_add (add_le_add (add_le_add h₁.2 h₂.2) h₃.2) hnLP).trans_eq
      (by unfold convexRetainedMarkedDefectConstant; ring)
  have hsM : IsSelfAdjoint (M z) := BoundedSymbol.operator_selfAdjoint _ volume
    (fun _ => Complex.conj_ofReal _)
  have hsA : IsSelfAdjoint A := convexDampedNumerator_selfAdjoint Ω ε ha hδ hδt hl hR r hr τ hτ s
  have hsb : IsSelfAdjoint b := convexReference_selfAdjoint ε ha hδ hδt hl hR r hr s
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

theorem uniform_convexDampedNumerator_markedDefect (ε : ℝ≥0)
    {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ R : ℝ, ∀ hR : 0 ≤ R, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ r : Point d,
            ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ∀ k : FixedProductMarkKind, ∀ H : ℝ, 0 ≤ H →
                ∀ z : ConvexRetainedPowers, ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                let P := positionProjection Ω
                let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s
                let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
                let M := (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
                  R s k H z).operator volume
                IsHilbertSchmidt ((A * P - P * b) * M) ∧
                  hilbertSchmidtNorm ((A * P - P * b) * M) ≤
                    (fixedProductMarkGain ε k H *
                        convexRetainedMarkedDefectConstant ε a ha δ T R k z τ +
                      Real.sqrt (fixedProductMarkGain ε k H) *
                        Real.sqrt (convexRetainedMarkedDampedSquareConstant ε a ha δ T k
                          (z.advance fixedLowXRootPowers) fixedLowXRootPowers)) *
                            Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR s hs hs1 r hr k H hH z τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  exact convexDampedNumerator_markedDefect_control Ω hfinite hpos hd4 ε
    ha hδ hδt htT hl hl2 hR hs hs1 hp r hr k hH z τ hτ

end HighDimensionalNeumannPolya
