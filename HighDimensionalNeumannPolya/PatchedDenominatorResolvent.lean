module

public import HighDimensionalNeumannPolya.WeightedRootMultiplierResolvent
public import HighDimensionalNeumannPolya.BoundedSymbolLinear

/-!
A continued denominator may be patched away from the fixed angular
support. The actual localized sandwich is unchanged. Its resolvent is
the identity on both sides of the complementary multiplier.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

def patchedDenominatorSymbol (s : Set α) (hs : MeasurableSet s)
    (f : α → ℂ) (hf : Measurable f) (q : ℂ) (K : ℝ≥0)
    (hK : ∀ x ∈ s, ‖f x‖ ≤ K) : BoundedSymbol α where
  symbol x := if x ∈ s then f x else q
  measurable := hf.ite hs measurable_const
  bound := K + ‖q‖₊
  norm_le x := by
    by_cases hx : x ∈ s
    · simpa only [hx, ↓reduceIte, NNReal.coe_add, coe_nnNorm] using
        (hK x hx).trans (le_add_of_nonneg_right (norm_nonneg q))
    · simpa only [hx, ↓reduceIte, NNReal.coe_add, coe_nnNorm] using
        (le_add_of_nonneg_left K.coe_nonneg : ‖q‖ ≤ (K : ℝ) + ‖q‖)

theorem patchedDenominator_re_lower (s : Set α) (hs : MeasurableSet s)
    (f : α → ℂ) (hf : Measurable f) (q : ℂ) (K : ℝ≥0)
    (hK : ∀ x ∈ s, ‖f x‖ ≤ K) {a : ℝ}
    (hfreal : ∀ x ∈ s, a ≤ (f x).re) (hq : a ≤ q.re) (x : α) :
    a ≤ ((patchedDenominatorSymbol s hs f hf q K hK).symbol x).re := by
  by_cases hx : x ∈ s
  · simpa only [patchedDenominatorSymbol, hx, ↓reduceIte] using hfreal x hx
  · simpa only [patchedDenominatorSymbol, hx, ↓reduceIte] using hq

theorem patchedDenominator_im_lower (s : Set α) (hs : MeasurableSet s)
    (f : α → ℂ) (hf : Measurable f) (q : ℂ) (K : ℝ≥0)
    (hK : ∀ x ∈ s, ‖f x‖ ≤ K) {c : ℝ}
    (hfim : ∀ x ∈ s, c ≤ (f x).im) (hq : c ≤ q.im) (x : α) :
    c ≤ ((patchedDenominatorSymbol s hs f hf q K hK).symbol x).im := by
  by_cases hx : x ∈ s
  · simpa only [patchedDenominatorSymbol, hx, ↓reduceIte] using hfim x hx
  · simpa only [patchedDenominatorSymbol, hx, ↓reduceIte] using hq

theorem boundedSymbolComplexRoot_inverse_eq (μ : Measure α) (m : BoundedSymbol α)
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ x, δ ^ 2 ≤ (m.symbol x).re) :
    Ring.inverse ((boundedSymbolComplexRoot m).operator μ) =
      (inversePrincipalRootBoundedSymbol m.symbol m.measurable hδ hm).operator μ := by
  have hnorm (x : α) : δ ≤ ‖(boundedSymbolComplexRoot m).symbol x‖ := by
    have hs := principalRoot_norm_sq (m.symbol x)
    change δ ≤ ‖Complex.sqrt (m.symbol x)‖
    nlinarith only [hs, hm x, Complex.re_le_norm (m.symbol x),
      norm_nonneg (Complex.sqrt (m.symbol x))]
  rw [boundedSymbolComplexInverse_operator_eq μ _ hδ hnorm]
  exact BoundedSymbol.operator_eq_of_symbol_eq _ μ _ (fun _ => rfl)

theorem patchedDenominator_localized_inverse_eq (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) (f : α → ℂ) (hf : Measurable f)
    (q : ℂ) (K : ℝ≥0) (hK : ∀ x ∈ s, ‖f x‖ ≤ K)
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ x, δ ^ 2 ≤
      ((patchedDenominatorSymbol s hs f hf q K hK).symbol x).re)
    (b J : BoundedSymbol α) (hb : ∀ x ∉ s, b.symbol x = 0)
    (hJ : ∀ x ∈ s, J.symbol x = (Complex.sqrt (f x))⁻¹) :
    Ring.inverse ((boundedSymbolComplexRoot
        (patchedDenominatorSymbol s hs f hf q K hK)).operator μ) * b.operator μ =
      J.operator μ * b.operator μ := by
  rw [boundedSymbolComplexRoot_inverse_eq μ _ hδ hm,
    ← boundedSymbolMul_operator, ← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro x
  by_cases hx : x ∈ s
  · simp only [boundedSymbolMul, inversePrincipalRootBoundedSymbol,
      patchedDenominatorSymbol, hx, ↓reduceIte, hJ x hx]
  · simp only [boundedSymbolMul, hb x hx, mul_zero]

section Algebra

variable {A : Type*} [Ring A]

theorem relativeResolvent_identity_right (T C : A)
    (hT : IsUnit (1 - T)) (hC : T * C = 0) :
    relativeResolvent T * C = C := by
  have he : (1 - T) * C = C := by rw [sub_mul, one_mul, hC, sub_zero]
  calc
    _ = relativeResolvent T * ((1 - T) * C) := congrArg _ he.symm
    _ = C := by
      rw [← mul_assoc]
      change Ring.inverse (1 - T) * (1 - T) * C = C
      rw [Ring.inverse_mul_cancel _ hT, one_mul]

theorem relativeResolvent_identity_left (T C : A)
    (hT : IsUnit (1 - T)) (hC : C * T = 0) :
    C * relativeResolvent T = C := by
  have he : C * (1 - T) = C := by rw [mul_sub, mul_one, hC, sub_zero]
  calc
    _ = (C * (1 - T)) * relativeResolvent T :=
      congrArg (fun v => v * relativeResolvent T) he.symm
    _ = C := by
      rw [mul_assoc]
      change C * ((1 - T) * Ring.inverse (1 - T)) = C
      rw [Ring.mul_inverse_cancel _ hT, mul_one]

end Algebra

theorem patchedDenominator_localized_resolvent_bound (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) (f : α → ℂ) (hf : Measurable f)
    (q : ℂ) (K : ℝ≥0) (hK : ∀ x ∈ s, ‖f x‖ ≤ K)
    {δ : ℝ} (hδ : 0 < δ)
    (hfre : ∀ x ∈ s, δ ^ 2 ≤ (f x).re) (hqre : δ ^ 2 ≤ q.re)
    (F b J : BoundedSymbol α)
    (hFreal : ∀ x, (F.symbol x).im = 0) (hF : ∀ x, 1 ≤ (F.symbol x).re)
    (hb : ∀ x ∉ s, b.symbol x = 0)
    (hbreal : ∀ x, (starRingEnd ℂ) (b.symbol x) = b.symbol x)
    (hJ : ∀ x ∈ s, J.symbol x = (Complex.sqrt (f x))⁻¹)
    (Z : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hZ : IsSelfAdjoint Z)
    {C : ℝ} (hC : 0 ≤ C)
    (hfF : ∀ x ∈ s, ‖f x‖ ≤ C ^ 2 * ((F.symbol x).re) ^ 2)
    (hqF : ∀ x ∉ s, ‖q‖ ≤ C ^ 2 * ((F.symbol x).re) ^ 2)
    {c : ℝ≥0} (hc : 0 < c)
    (hfim : ∀ x ∈ s, (c : ℝ) ≤ (f x).im) (hqim : (c : ℝ) ≤ q.im) :
    let T := J.operator μ * b.operator μ * Z * b.operator μ * J.operator μ
    IsUnit (1 - T) ∧
      ‖Ring.inverse (F.operator μ) * relativeResolvent T *
          Ring.inverse (F.operator μ)‖ ≤ C ^ 2 / c := by
  let m := patchedDenominatorSymbol s hs f hf q K hK
  have hm := patchedDenominator_re_lower s hs f hf q K hK hfre hqre
  have hi := patchedDenominator_im_lower s hs f hf q K hK hfim hqim
  have hpoint (x : α) : ‖m.symbol x‖ ≤ C ^ 2 * ((F.symbol x).re) ^ 2 := by
    by_cases hx : x ∈ s
    · simpa only [m, patchedDenominatorSymbol, hx, ↓reduceIte] using hfF x hx
    · simpa only [m, patchedDenominatorSymbol, hx, ↓reduceIte] using hqF x hx
  have hbself := b.operator_selfAdjoint μ hbreal
  have hmid : IsSelfAdjoint (b.operator μ * Z * b.operator μ) := by
    simp only [isSelfAdjoint_iff, star_mul, hbself.star_eq, hZ.star_eq, mul_assoc]
  have h := weightedRootMultiplier_relativeResolvent_bound μ m F hδ hm
    hFreal hF hC hpoint (b.operator μ * Z * b.operator μ) hmid hc
    (Filter.Eventually.of_forall hi)
  have hleft := patchedDenominator_localized_inverse_eq μ s hs f hf q K hK
    hδ hm b J hb hJ
  have hright : b.operator μ * Ring.inverse ((boundedSymbolComplexRoot m).operator μ) =
      b.operator μ * J.operator μ := by
    rw [boundedSymbolComplexRoot_inverse_eq μ m hδ hm,
      boundedSymbol_operator_mul_comm μ, ← boundedSymbolComplexRoot_inverse_eq μ m hδ hm,
      hleft, boundedSymbol_operator_mul_comm μ J b]
  simpa only [mul_assoc, ← hleft, ← hright] using h

end HighDimensionalNeumannPolya
