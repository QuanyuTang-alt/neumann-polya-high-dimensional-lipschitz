module

public import HighDimensionalNeumannPolya.RetainedPathDenominators

/-!
The complete original polynomial relative trace is exactly its finite
weighted family of retained words. On the untruncated angular region,
the transported family reassembles to the same original test polynomial
at the actual Gaussian denominator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem complex_list_map_flatMap_sum {α β : Type*} (as : List α)
    (f : α → List β) (g : β → ℂ) :
    ((as.flatMap f).map g).sum = (as.map (fun a => ((f a).map g).sum)).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

theorem complex_finset_toList_map_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  classical
  simpa only [Finset.toList_toFinset] using (List.sum_toFinset f s.nodup_toList).symm

theorem originalPolynomialWordFamily_sum (q : ℝ[X]) (κ : ℝ)
    (f : List RetainedRadialCoefficient → ℂ) :
    ((originalPolynomialWordFamily q κ).map (fun w => w.1 * f w.2)).sum =
      ∑ n ∈ originalPolynomialDegrees q, originalPolynomialPowerCoefficient q κ n *
        ((numeratorPowerChoices n).map (fun ss =>
          numeratorChoiceCoefficient ss * f (numeratorChoiceLetters ss))).sum := by
  unfold originalPolynomialWordFamily
  rw [complex_list_map_flatMap_sum, complex_finset_toList_map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [List.map_map, Function.comp_def]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ss _
  ring

variable {d : ℕ}

def RetainedRadialCoefficient.physicalSymbol (s : RetainedRadialCoefficient)
    (ε : ℝ≥0) {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R : ℝ) :
    BoundedSymbol (Point d) :=
  (⟨s.powers, s.positiveCutoff⟩ : PositiveRetainedPowers).physicalSymbol ε ha ht hl r hr R

def retainedPhysicalFamilyRelativeTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (ws : List (ℂ × List RetainedRadialCoefficient)) : ℂ :=
  (ws.map (fun w => w.1 * scalarSourceRelativeTrace Ω τ hτ w.2
    (fun s => s.physicalSymbol ε ha ht hl r hr R) RetainedRadialCoefficient.kind)).sum

def retainedRawFamilyRelativeTrace (Ω : Opens (Point d)) {a : ℝ} (ha : 0 < a)
    (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (ws : List (ℂ × List RetainedRadialCoefficient)) : ℂ :=
  (ws.map (fun w => w.1 * sourceRadialListRelativeTrace Ω 0 τ hτ
    (w.2.map (fun s => s.radialLetter ha R)))).sum

theorem numeratorChoiceLetters_physicalRelativeTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (ss : List NumeratorPathKind) :
    scalarSourceRelativeTrace Ω τ hτ (numeratorChoiceLetters ss)
      (fun s => s.physicalSymbol ε ha ht hl r hr R) RetainedRadialCoefficient.kind =
        scalarSourceRelativeTrace Ω τ hτ
          ((numeratorChoicePath ss).close PositiveRetainedPowers.combine)
          (fun x => x.1.physicalSymbol ε ha ht hl r hr R) Prod.snd := by
  unfold numeratorChoiceLetters
  rw [scalarSourceRelativeTrace_map]
  rfl

theorem numeratorChoiceLetters_rawRelativeTrace (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (ss : List NumeratorPathKind) :
    sourceRadialListRelativeTrace Ω 0 τ hτ
      ((numeratorChoiceLetters ss).map (fun s => s.radialLetter ha R)) =
        scalarSourceRelativeTrace Ω τ hτ
          ((numeratorChoicePath ss).close PositiveRetainedPowers.combine)
          (fun x => (x.1.radialProfile ha R).symbol 0) Prod.snd := by
  simp only [numeratorChoiceLetters, RetainedRadialCoefficient.radialLetter,
    PositiveRetainedPowers.radialProfile, sourceRadialListRelativeTrace,
    scalarSourceRelativeTrace, scalarSourceWordOperator, sourceRadialWordOperator,
    sourceRadialFreeCoefficient, scalarRadialWord, scalarSourceFreeValue,
    SourceRadialLetter.operator, List.map_map, Function.comp_def]

theorem fixedLowXDampedNumerator_originalPolynomial_relativeTrace_family
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (q : ℝ[X]) (hq₀ : q.coeff 0 = 0)
    (hq₁ : q.coeff 1 = 0) (κ : ℝ) :
    originalTestRelativeTrace Ω
      (fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ)
      (fixedLowXClassicalValue ε a t l R r) q.eval κ =
        retainedPhysicalFamilyRelativeTrace Ω ε ha (hδ.trans_le hδt) hl r hr R τ hτ
          (originalPolynomialWordFamily q κ) := by
  rw [(fixedLowXDampedNumerator_originalPolynomial_relativeTrace_paths Ω hfinite ε ha hδ hδt
    hl hR r hr τ hτ q hq₀ hq₁ κ).2]
  unfold retainedPhysicalFamilyRelativeTrace
  rw [originalPolynomialWordFamily_sum q κ (fun xs => scalarSourceRelativeTrace Ω τ hτ xs
    (fun s => s.physicalSymbol ε ha (hδ.trans_le hδt) hl r hr R) RetainedRadialCoefficient.kind)]
  simp_rw [numeratorChoiceLetters_physicalRelativeTrace]

theorem rawRetainedNumerator_originalPolynomial_relativeTrace_family
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) {a : ℝ}
    (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (q : ℝ[X]) (hq₀ : q.coeff 0 = 0) (hq₁ : q.coeff 1 = 0) (κ : ℝ) :
    originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
      (rawRetainedClassicalValue a R) q.eval κ =
        retainedRawFamilyRelativeTrace Ω ha R τ hτ (originalPolynomialWordFamily q κ) := by
  rw [(rawRetainedNumerator_originalPolynomial_relativeTrace_paths Ω hfinite ha R τ hτ
    q hq₀ hq₁ κ).2]
  unfold retainedRawFamilyRelativeTrace
  rw [originalPolynomialWordFamily_sum q κ (fun xs =>
    sourceRadialListRelativeTrace Ω 0 τ hτ (xs.map (fun s => s.radialLetter ha R)))]
  simp_rw [numeratorChoiceLetters_rawRelativeTrace]

theorem originalPolynomialGFamilyTransported_eq_on_low
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t R G : ℝ) (r y : Point d)
    (τ : ℝ≥0) (hτ : 0 < τ) (q : ℝ[X]) (hq₀ : q.coeff 0 = 0)
    (hq₁ : q.coeff 1 = 0) (κ : ℝ) (hg : physicalRegularization ε y ≤ G) :
    retainedGFamilyTransportedTrace Ω ε ha t R G r τ hτ
      (originalPolynomialWordFamily q κ) y =
        (Real.exp (t + physicalRegularization ε y) : ℂ) *
          originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
            (rawRetainedClassicalValue a R) q.eval (κ * gaussianFrozenDenominator ε t r y) := by
  rw [rawRetainedNumerator_originalPolynomial_relativeTrace_family Ω hfinite ha R τ hτ q hq₀ hq₁]
  unfold retainedGFamilyTransportedTrace retainedRawFamilyRelativeTrace
  rw [originalPolynomialWordFamily_sum q κ (fun xs =>
    retainedGWordTransportedTrace Ω ε ha t R G r y τ hτ xs),
    originalPolynomialWordFamily_sum q (κ * gaussianFrozenDenominator ε t r y) (fun xs =>
      sourceRadialListRelativeTrace Ω 0 τ hτ (xs.map (fun s => s.radialLetter ha R))),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn2 := (Finset.mem_filter.mp hn).2
  simp_rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ss hss
  rw [retainedGWordTransportedTrace, numeratorPowerChoices_GWordCoefficient ε t G r y n
    (by omega) ss hss, retainedGBump_one hg, Complex.ofReal_one, one_pow, one_mul]
  have hc := originalPolynomialPowerCoefficient_mul_inverse q κ
    (gaussianFrozenDenominator ε t r y) n
  calc
    _ = (Real.exp (t + physicalRegularization ε y) : ℂ) *
        (originalPolynomialPowerCoefficient q κ n *
          ((gaussianFrozenDenominator ε t r y)⁻¹ : ℂ) ^ (2 * n)) *
        (numeratorChoiceCoefficient ss * sourceRadialListRelativeTrace Ω 0 τ hτ
          ((numeratorChoiceLetters ss).map (fun s => s.radialLetter ha R))) := by ring
    _ = _ := by rw [hc]; ring

end HighDimensionalNeumannPolya
