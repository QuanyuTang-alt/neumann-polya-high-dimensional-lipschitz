module

public import HighDimensionalNeumannPolya.ConvexSingleTrace

/-!
The literal derivative of each cutoff letter is a marked high-frequency
multiplier. Open projection words and damped products retain its small
factor; no extra comparison assumption is made.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def convexIncrementPowers (w : FixedProductPowers) : ConvexRetainedPowers := ⟨w, 0, 1⟩

variable {d : ℕ}

theorem convexLowXIncrementOperator_marked (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (w : FixedProductPowers) :
    convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR r hr w =
      (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
        R s .highX (2 * (R - 1)) (convexIncrementPowers w)).operator volume := by
  rw [← convexLowXIncrementOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr w]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  exact congrArg Complex.ofReal (congrFun
    (physicalConvexRetainedProduct_increment_high_factor ε a t l r hR s
      (convexIncrementPowers w) (by norm_num [convexIncrementPowers])) (physicalMomentum ξ))

theorem convexLowXIncrementOperator_norm_le (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (w : FixedProductPowers) :
    ‖convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR r hr w‖ ≤
      fixedProductLowXBound δ (2 * R) w := by
  rw [← convexLowXIncrementOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr w]
  exact convexRetainedSymbol_norm_le ε ha hδ hδt hl hR hs hs1 r hr _ (by norm_num)

theorem convexLowXIncrementOperator_selfAdjoint (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (w : FixedProductPowers) :
    IsSelfAdjoint (convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR r hr w) := by
  rw [convexLowXIncrementOperator]
  rw [isSelfAdjoint_iff]
  change (((fixedProductLowXSymbol ε a ha δ t l (2 * R) hδ hδt hl
    (by positivity) r hr w).operator volume -
      (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr w).operator volume).adjoint) = _
  rw [map_sub,
    (fixedProductLowXSymbol_selfAdjoint ε ha hδ hδt hl
      (by positivity : 0 ≤ 2 * R) r hr w).adjoint_eq,
    (fixedProductLowXSymbol_selfAdjoint ε ha hδ hδt hl hR r hr w).adjoint_eq]

theorem convexLowXIncrementOperator_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (w : FixedProductPowers) :
    let P := positionProjection Ω
    let D := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl (by linarith) r hr w
    IsHilbertSchmidt (D * P - P * D) ∧ hilbertSchmidtNorm (D * P - P * D) ≤
      fixedProductMarkGain ε .highX (2 * (R - 1)) *
        convexRetainedMarkedCommutatorConstant ε a ha δ T .highX (convexIncrementPowers w) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  dsimp only
  rw [convexLowXIncrementOperator_marked ε ha hδ hδt hl (by linarith) hs hs1 r hr w]
  exact convexMarkedRetainedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT hl hl2
    hs hs1 hp r hr R .highX (by linarith) (convexIncrementPowers w)

def convexIncrementOpenBudget (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (w : FixedProductPowers) (us : List FixedProductPowers)
    (v : FixedProductPowers) : ℝ :=
  convexRetainedMarkedOpenBudget ε a ha δ T R .highX (convexIncrementPowers w) us v

theorem convexLowXIncrement_openWord_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (w : FixedProductPowers) (us : List FixedProductPowers) (v : FixedProductPowers) :
    let hR0 : 0 ≤ R := (by linarith)
    let P := positionProjection Ω
    let D := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr w
    let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR0 hs hs1 r hr
    let Y := projectionWord P (us.map letter)
    let U := projectionFreeProduct (us.map letter)
    let W := (letter v).operator
    IsHilbertSchmidt (D * Y * W - D * U * W * P) ∧
      hilbertSchmidtNorm (D * Y * W - D * U * W * P) ≤
        fixedProductMarkGain ε .highX (2 * (R - 1)) *
          convexIncrementOpenBudget ε a ha δ T R w us v *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hR0 : 0 ≤ R := by linarith
  let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR0 hs hs1 r hr
  let M (z : ConvexRetainedPowers) :=
    (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
      R s .highX (2 * (R - 1)) z).operator volume
  have hm (z : ConvexRetainedPowers) (u : FixedProductPowers) :
      M (z.advance u) = M z * (letter u).operator :=
    (convexMarkedRetainedSymbol_mul_letter ε ha hδ hδt hl hR0 hs hs1 r hr
      .highX (2 * (R - 1)) z u).symm
  have hfree := projectionPrefix_freeProduct M ConvexRetainedPowers.advance letter us
    (fun z u _ => hm z u) (convexIncrementPowers w)
  have h := convexRetainedMarkedOpenWord_bound Ω hfinite hpos hd ε ha hδ hδt htT hl hl2
    hR0 hs hs1 hp r hr .highX (H := 2 * (R - 1)) (by linarith)
      (convexIncrementPowers w) us v
  dsimp only at h ⊢
  dsimp only [M, letter] at hm hfree
  rw [hm, ← hfree] at h
  rw [convexLowXIncrementOperator_marked ε ha hδ hδt hl hR0 hs hs1 r hr w]
  exact h

theorem convexLowXIncrement_freeWord_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (w : FixedProductPowers) (us : List FixedProductPowers) (v : FixedProductPowers) :
    let hR0 : 0 ≤ R := (by linarith)
    let P := positionProjection Ω
    let D := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr w
    let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR0 hs hs1 r hr
    let C := D * projectionFreeProduct (us.map letter) * (letter v).operator
    let z := (us.foldl ConvexRetainedPowers.advance (convexIncrementPowers w)).advance v
    IsSelfAdjoint C ∧ IsHilbertSchmidt (C * P - P * C) ∧
      hilbertSchmidtNorm (C * P - P * C) ≤
        fixedProductMarkGain ε .highX (2 * (R - 1)) *
          convexRetainedMarkedCommutatorConstant ε a ha δ T .highX z *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hR0 : 0 ≤ R := by linarith
  let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR0 hs hs1 r hr
  let M (z : ConvexRetainedPowers) :=
    (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
      R s .highX (2 * (R - 1)) z).operator volume
  have hm (z : ConvexRetainedPowers) (u : FixedProductPowers) :
      M (z.advance u) = M z * (letter u).operator :=
    (convexMarkedRetainedSymbol_mul_letter ε ha hδ hδt hl hR0 hs hs1 r hr
      .highX (2 * (R - 1)) z u).symm
  have hfree := projectionPrefix_freeProduct M ConvexRetainedPowers.advance letter us
    (fun z u _ => hm z u) (convexIncrementPowers w)
  have he :
      convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr w *
          projectionFreeProduct (us.map letter) * (letter v).operator =
        M ((us.foldl ConvexRetainedPowers.advance (convexIncrementPowers w)).advance v) := by
    rw [hm, ← hfree, convexLowXIncrementOperator_marked ε ha hδ hδt hl hR0 hs hs1 r hr w]
  dsimp only
  rw [he]
  refine ⟨BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _), ?_⟩
  exact convexMarkedRetainedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT hl hl2
    hs hs1 hp r hr R .highX (by linarith)
      ((us.foldl ConvexRetainedPowers.advance (convexIncrementPowers w)).advance v)

def convexIncrementDampedConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (v w : FixedProductPowers) : ℝ :=
  Real.sqrt (convexRetainedMarkedDampedSquareConstant ε a ha δ T .highX
    (convexIncrementPowers v) w)

theorem convexLowXIncrement_damped_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let hR0 : 0 ≤ R := (by linarith)
    let D := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr v
    let W := convexLowXOperator ε a ha δ t l R hδ hδt hl hR0 r hr w s
    let L := D * dampedPositionOperator Ω τ hτ * W
    IsHilbertSchmidt L ∧ hilbertSchmidtNorm L ≤
      Real.sqrt (fixedProductMarkGain ε .highX (2 * (R - 1))) *
        convexIncrementDampedConstant ε a ha δ T v w * Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hR0 : 0 ≤ R := by linarith
  dsimp only
  rw [convexLowXIncrementOperator_marked ε ha hδ hδt hl hR0 hs hs1 r hr v,
    convexLowXOperator_factor ε ha hδ hδt hl hR0 hs hs1 r hr w]
  let S := convexRetainedMarkedDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
    R s .highX (2 * (R - 1)) (convexIncrementPowers v) w τ hτ
  have he :
      (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr
        R s .highX (2 * (R - 1)) (convexIncrementPowers v)).operator volume *
        dampedPositionOperator Ω τ hτ *
          ((fixedProductWordSymbol ε a ha t l (hδ.trans_le hδt) hl r hr w).operator volume *
            (convexLowXCutoffSymbol ε t R s hs hs1).operator volume) =
      S * (convexLowXCutoffSymbol ε t R s hs hs1).operator volume := by
    simp only [S, convexRetainedMarkedDampedOperator, supportedProfileOperator,
      supportedDampedOperator, ← ContinuousLinearMap.mul_def, mul_assoc]
    rfl
  rw [he]
  have h := convexRetainedMarkedDamped_hilbertSchmidt_bound Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hs hs1 hp r hr R .highX (H := 2 * (R - 1)) (by linarith)
      (convexIncrementPowers v) w τ hτ
  exact ⟨h.1.comp_right _, (hilbertSchmidtNorm_mul_contraction_right h.1
    ((convexLowXCutoffSymbol ε t R s hs hs1).norm_operator_le volume)).trans h.2⟩

end HighDimensionalNeumannPolya
