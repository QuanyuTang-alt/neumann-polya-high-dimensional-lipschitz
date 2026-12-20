module

public import HighDimensionalNeumannPolya.AnchoredScalarSourceWords
public import HighDimensionalNeumannPolya.RetainedGAnchoredProfiles
public import HighDimensionalNeumannPolya.BudgetedSourceTwoDampedTrace

/-!
Genuine retained mixed words with exact support anchors. Every remaining
kernel uses its actual fixed-damping norm budget; one damped factor gives
a relative Hilbert--Schmidt bound for the entire remaining word.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

abbrev RetainedGKernelLetter := PositiveRetainedGPowers × RadialKernelKind

def retainedGCompactWordBudget (δ R : ℝ) (τ : ℝ≥0) (xs : List RetainedGKernelLetter) : ℝ :=
  (xs.map (fun x => fixedProductLowXBound δ R x.1.powers.retained.powers *
    x.2.normBudget τ)).prod

theorem retainedGCompactWordBudget_nonneg {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (τ : ℝ≥0) (xs : List RetainedGKernelLetter) : 0 ≤ retainedGCompactWordBudget δ R τ xs := by
  apply List.prod_nonneg
  intro b hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
  exact mul_nonneg (fixedProductLowXBound_nonneg hδ hR _) (x.2.normBudget_nonneg τ)

variable {d : ℕ}

def retainedGCompactWordOperator (Ω : Opens (Point d)) (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedGKernelLetter) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  anchoredScalarSourceWordOperator Ω τ hτ ((physicalSupportAnchorSymbol ε t).operator volume) xs
    (fun x => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G x.1.powers x.1.positiveCutoff) Prod.snd

theorem retainedGCompactWordOperator_append (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (xs ys : List RetainedGKernelLetter) :
    retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ (xs ++ ys) =
      retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ xs *
        retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ ys :=
  anchoredScalarSourceWordOperator_append Ω τ hτ _ xs ys _ _

theorem retainedGCompactWordOperator_norm_le (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedGKernelLetter) :
    ‖retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ xs‖ ≤
      retainedGCompactWordBudget δ R τ xs := by
  induction xs with
  | nil =>
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (by intro x; change ‖x‖ ≤ 1 * ‖x‖; rw [one_mul])
  | cons x xs ih =>
    let m := retainedGPowerSymbol ε ha hδ hδt hl hR r hr G x.1.powers x.1.positiveCutoff
    let E := (physicalSupportAnchorSymbol (d := d) ε t).operator volume
    have hm : ‖m.operator volume * x.2.operator Ω τ hτ * E‖ ≤
        fixedProductLowXBound δ R x.1.powers.retained.powers * x.2.normBudget τ := by
      apply (norm_mul_le _ _).trans
      apply (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul (m.norm_operator_le volume)
          (x.2.norm_operator_le Ω τ hτ) (norm_nonneg _) m.bound.coe_nonneg))
        ((physicalSupportAnchorSymbol ε t).norm_operator_le volume) (norm_nonneg _)
        (mul_nonneg m.bound.coe_nonneg (x.2.normBudget_nonneg τ))).trans_eq
      change (_ * _) * (1 : ℝ) = _
      rw [mul_one]
      rfl
    change ‖(m.operator volume * x.2.operator Ω τ hτ * E) *
      retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ xs‖ ≤
      (fixedProductLowXBound δ R x.1.powers.retained.powers * x.2.normBudget τ) *
        retainedGCompactWordBudget δ R τ xs
    exact (norm_mul_le _ _).trans (mul_le_mul hm ih (norm_nonneg _)
      (mul_nonneg (fixedProductLowXBound_nonneg hδ hR _) (x.2.normBudget_nonneg τ)))

theorem retainedGCompactWordOperator_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedGKernelLetter) (hne : xs ≠ []) :
    IsTraceClass (retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ xs) := by
  apply anchoredScalarSourceWordOperator_isTraceClass Ω τ hτ _ xs hne _ _
  intro x _
  exact physicalSupportedKernelAnchor_isTraceClass Ω hfinite ε
    (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G x.1.powers)
    (physicalRetainedGPower_supported ε ha t l r R G x.1.powers) _ (fun _ => rfl) τ hτ x.2

theorem retainedGCompactWordOperator_trace_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedGKernelLetter) (hn : 2 ≤ xs.length) :
    operatorTrace (retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ xs) =
      operatorTrace (scalarSourceWordOperator Ω τ hτ xs
        (fun x => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G x.1.powers x.1.positiveCutoff)
        Prod.snd) := by
  have ht := scalarSourceWordOperator_isTraceClass Ω hfinite 0 τ hτ
    (physicalSupportEndpoint ε t d) xs hn
    (fun x => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G x.1.powers x.1.positiveCutoff) Prod.snd
    (fun x _ => physicalSupportEndpoint_mul_supported ε
      (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G x.1.powers)
      (physicalRetainedGPower_supported ε ha t l r R G x.1.powers) _ (fun _ => rfl))
  exact (anchoredScalarSourceWordOperator_trace_eq Ω τ hτ _ xs
    (by intro h; rw [h, List.length_nil] at hn; omega) _ _
    (fun x _ => physicalSupportAnchorSymbol_mul_retained ε ha hδ hδt hl hR r hr G x.1) ht).2

theorem retainedGCompactWordOperator_damped_split (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (before after : List RetainedGKernelLetter)
    (v : PositiveRetainedGPowers) :
    retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ
      (before ++ (v, .damped) :: after) =
      retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ before *
        retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G v τ hτ *
          retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ after := by
  rw [retainedGCompactWordOperator_append]
  change _ * (_ * _) = _
  exact (mul_assoc _ _ _).symm

theorem retainedGCompactWordOperator_damped_hilbertSchmidt_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 1 + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (before after : List RetainedGKernelLetter)
    (v : PositiveRetainedGPowers) :
    let Y := retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ
      (before ++ (v, .damped) :: after)
    IsHilbertSchmidt Y ∧ hilbertSchmidtNorm Y ≤
      (retainedGCompactWordBudget δ R τ before * retainedGCompactWordBudget δ R τ after *
        Real.sqrt (retainedGAnchoredSquareConstant ε a ha δ T v.powers)) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  dsimp only
  rw [retainedGCompactWordOperator_damped_split]
  let A := retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ before
  let Z := retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ after
  let S := retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G v τ hτ
  have hS := retainedGAnchoredDamped_hilbertSchmidt_bound Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hp r hr G v τ hτ
  have hA := retainedGCompactWordOperator_norm_le Ω ε ha hδ hδt hl hR r hr G τ hτ before
  have hZ := retainedGCompactWordOperator_norm_le Ω ε ha hδ hδt hl hR r hr G τ hτ after
  refine ⟨(hS.1.comp_left A).comp_right Z, ?_⟩
  calc
    _ ≤ ‖Z‖ * hilbertSchmidtNorm (A * S) := hilbertSchmidtNorm_comp_right_le (hS.1.comp_left A) Z
    _ ≤ ‖Z‖ * (‖A‖ * hilbertSchmidtNorm S) :=
      mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_comp_left_le hS.1 A) (norm_nonneg _)
    _ ≤ retainedGCompactWordBudget δ R τ after *
        (retainedGCompactWordBudget δ R τ before *
          (Real.sqrt (retainedGAnchoredSquareConstant ε a ha δ T v.powers) *
            Real.sqrt (relativeHeatMass Ω hfinite))) :=
      mul_le_mul hZ (mul_le_mul hA hS.2 (hilbertSchmidtNorm_nonneg _)
        (retainedGCompactWordBudget_nonneg hδ hR τ before))
        (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _))
        (retainedGCompactWordBudget_nonneg hδ hR τ after)
    _ = _ := by ring

end HighDimensionalNeumannPolya
