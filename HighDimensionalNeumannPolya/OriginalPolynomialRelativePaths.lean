module

public import HighDimensionalNeumannPolya.OriginalPolynomialScalarExpansion

/-!
Integrated identities for the actual original test polynomial. Free
integrability is proved before interchanging either finite sum with the
Bochner integral. The operator and classical expansions use the same
ordered paths and coefficients.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

set_option maxHeartbeats 1000000

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def originalTestRelativeTrace (Ω : Opens (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) (b : Point d → ℝ)
    (f : ℝ → ℝ) (κ : ℝ) : ℂ :=
  operatorTrace (cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ)) A) -
    (domainVolume (Ω : Set (Point d)) : ℂ) *
      ∫ ξ, (rescaledRealTest f κ (b ξ) : ℂ)

theorem scalarSourceFreeValue_integrable {β : Type*} (v : ℝ)
    (C : CompactRadialProfile) (xs : List β) (hne : xs ≠ [])
    (f : β → BoundedSymbol (Point d))
    (hC : ∀ x ∈ xs, ∀ ξ, (C.symbol v).symbol ξ * (f x).symbol ξ = (f x).symbol ξ) :
    Integrable (scalarSourceFreeValue xs f) := by
  let as := xs.map (fun x => unbudgetedSourceLetter (f x) .position)
  have hna : as ≠ [] := by
    intro h
    exact hne (List.map_eq_nil_iff.mp h)
  have hCa : ∀ a ∈ as, ∀ ξ,
      (C.symbol v).symbol ξ * a.weight.symbol.symbol ξ = a.weight.symbol.symbol ξ := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact hC x hx
  have h := budgetedSourceFree_integrable v C as hna hCa
  have he : (budgetedSourceFreeSymbol as).symbol = scalarSourceFreeValue xs f := by
    funext ξ
    simp only [as, budgetedSourceFreeSymbol, boundedSymbolProduct_symbol,
      List.map_map, Function.comp_def, unbudgetedSourceLetter,
      BudgetedSymbol.boundedSymbol, scalarSourceFreeValue]
  exact he ▸ h

theorem kernelWord_scalar_free {α κ : Type*} (m : α → ℂ) (k : κ → ℂ)
    (xs : List (α × κ)) :
    kernelWord m k xs =
      (xs.map (fun x => k x.2)).prod * (xs.map (fun x => m x.1)).prod := by
  unfold kernelWord
  rw [List.prod_map_mul]
  exact mul_comm _ _

theorem physicalRetained_scalarFree_integrable (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R : ℝ)
    (xs : List (PositiveRetainedPowers × RadialKernelKind)) (hne : xs ≠ []) :
    Integrable (scalarSourceFreeValue xs
      (fun x => x.1.physicalSymbol ε ha ht hl r hr R)) :=
  scalarSourceFreeValue_integrable 0 (physicalSupportEndpoint ε t d) xs hne _
    (fun x _ ξ => x.1.physicalSymbol_endpoint ε ha ht hl r hr R ξ)

theorem radialRetained_scalarFree_integrable {a : ℝ} (ha : 0 < a) (R v : ℝ)
    (xs : List (PositiveRetainedPowers × RadialKernelKind)) (hne : xs ≠ []) :
    Integrable (scalarSourceFreeValue (d := d) xs
      (fun x => (x.1.radialProfile ha R).symbol v)) := by
  let ys : List SourceRadialLetter := xs.map (fun x => ⟨x.1.radialProfile ha R, x.2⟩)
  have hys : ys ≠ [] := by intro h; exact hne (List.map_eq_nil_iff.mp h)
  have h := scalarRadialWord_integrable (d := d) v ys hys
  have he : scalarRadialWord (d := d) v ys =
      scalarSourceFreeValue xs (fun x => (x.1.radialProfile ha R).symbol v) := by
    funext ξ
    simp only [ys, scalarRadialWord, scalarSourceFreeValue, List.map_map, Function.comp_def]
  exact he ▸ h

section IntegratedExpansion

variable {α : Type*}

theorem originalPolynomial_relativeTrace_paths
    (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ)
    (A : FreeL2 d →L[ℂ] FreeL2 d) (hA : IsSelfAdjoint A)
    (b : Point d → ℝ) (m : α → BoundedSymbol (Point d))
    (paths : List NumeratorPathKind → List (α × RadialKernelKind))
    (q : ℝ[X]) (hq₀ : q.coeff 0 = 0) (hq₁ : q.coeff 1 = 0) (κ : ℝ)
    (ht : ∀ n, 2 ≤ n → IsTraceClass (A ^ n) ∧
      operatorTrace (A ^ n) = ((numeratorPowerChoices n).map (fun ss =>
        numeratorChoiceCoefficient ss *
          operatorTrace (scalarSourceWordOperator Ω τ hτ (paths ss)
            (fun x => m x.1) Prod.snd))).sum)
    (hb : ∀ n, 2 ≤ n → ∀ ξ, (b ξ : ℂ) ^ n =
      ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss *
        kernelWord (fun a => (m a).symbol ξ) RadialKernelKind.freeScalar (paths ss))).sum)
    (hi : ∀ n, 2 ≤ n → ∀ ss ∈ numeratorPowerChoices n,
      Integrable (scalarSourceFreeValue (paths ss) (fun x => m x.1))) :
    Integrable (fun ξ => (rescaledRealTest q.eval κ (b ξ) : ℂ)) ∧
      originalTestRelativeTrace Ω A b q.eval κ =
        ∑ n ∈ originalPolynomialDegrees q, originalPolynomialPowerCoefficient q κ n *
          ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss *
            scalarSourceRelativeTrace Ω τ hτ (paths ss) (fun x => m x.1) Prod.snd)).sum := by
  let f := fun (_ : ℕ) (ss : List NumeratorPathKind) (ξ : Point d) => numeratorChoiceCoefficient ss *
    kernelWord (fun a => (m a).symbol ξ) RadialKernelKind.freeScalar (paths ss)
  have hif (n) (hn : 2 ≤ n) (ss) (hss : ss ∈ numeratorPowerChoices n) :
      Integrable (f n ss) := by
    dsimp only [f]
    simp_rw [kernelWord_scalar_free]
    exact ((hi n hn ss hss).const_mul _).const_mul _
  have hib (n) (hn : 2 ≤ n) : Integrable (fun ξ => (b ξ : ℂ) ^ n) := by
    simp_rw [hb n hn]
    exact integrable_list_map_sum volume (numeratorPowerChoices n) (f n) (hif n hn)
  have hint (n) (hn : 2 ≤ n) :
      (∫ ξ, (b ξ : ℂ) ^ n) =
        ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss *
          (paths ss |>.map (fun x => x.2.freeScalar)).prod *
            ∫ ξ, scalarSourceFreeValue (paths ss) (fun x => m x.1) ξ)).sum := by
    simp_rw [hb n hn]
    rw [integral_list_map_sum volume (numeratorPowerChoices n) (f n) (hif n hn)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ss _
    dsimp only [f]
    simp_rw [kernelWord_scalar_free]
    rw [integral_const_mul, integral_const_mul]
    simp only [scalarSourceFreeValue, mul_assoc]
  have hp (ξ : Point d) := originalPolynomial_scalar_high_power_expansion q hq₀ hq₁ κ (b ξ)
  have hiq : Integrable (fun ξ => (rescaledRealTest q.eval κ (b ξ) : ℂ)) := by
    simp_rw [hp]
    exact integrable_finsetSum _ (fun n hn =>
      (hib n (Finset.mem_filter.mp hn).2).const_mul _)
  refine ⟨hiq, ?_⟩
  have htr := cfc_originalPolynomial_trace_expansion A hA q hq₀ hq₁ κ
    (fun n hn => (ht n hn).1)
  unfold originalTestRelativeTrace
  rw [htr.2]
  simp_rw [hp]
  rw [integral_finsetSum (originalPolynomialDegrees q)
    (f := fun n ξ => originalPolynomialPowerCoefficient q κ n * (b ξ : ℂ) ^ n) (fun n hn =>
    (hib n (Finset.mem_filter.mp hn).2).const_mul _)]
  simp_rw [integral_const_mul]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn2 := (Finset.mem_filter.mp hn).2
  rw [(ht n hn2).2, hint n hn2]
  simp only [scalarSourceRelativeTrace]
  simp_rw [← List.sum_map_mul_left]
  rw [← complex_list_sum_sub]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ss _
  ring

end IntegratedExpansion

theorem fixedLowXDampedNumerator_originalPolynomial_relativeTrace_paths
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (q : ℝ[X]) (hq₀ : q.coeff 0 = 0)
    (hq₁ : q.coeff 1 = 0) (κ : ℝ) :
    let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
    let m := fun s : PositiveRetainedPowers =>
      s.physicalSymbol ε ha (hδ.trans_le hδt) hl r hr R
    Integrable (fun ξ => (rescaledRealTest q.eval κ (fixedLowXClassicalValue ε a t l R r ξ) : ℂ)) ∧
      originalTestRelativeTrace Ω A (fixedLowXClassicalValue ε a t l R r) q.eval κ =
        ∑ n ∈ originalPolynomialDegrees q, originalPolynomialPowerCoefficient q κ n *
          ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss *
            scalarSourceRelativeTrace Ω τ hτ
              ((numeratorChoicePath ss).close PositiveRetainedPowers.combine)
              (fun x => m x.1) Prod.snd)).sum := by
  dsimp only
  apply originalPolynomial_relativeTrace_paths Ω τ hτ
    (fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ)
    (fixedLowXDampedNumerator_selfAdjoint Ω ε ha hδ hδt hl hR r hr τ hτ)
    (fixedLowXClassicalValue ε a t l R r)
    (fun s => s.physicalSymbol ε ha (hδ.trans_le hδt) hl r hr R)
    (fun ss => (numeratorChoicePath ss).close PositiveRetainedPowers.combine) q hq₀ hq₁ κ
  · exact fun n hn =>
      fixedLowXDampedNumerator_pow_trace_paths Ω hfinite ε ha hδ hδt hl hR r hr τ hτ n hn
  · exact fun n hn ξ => fixedLowXClassicalValue_pow_paths ε ha hδ hδt hl hR r hr n
      (by omega) ξ
  · intro n hn ss hss
    apply physicalRetained_scalarFree_integrable ε ha (hδ.trans_le hδt) hl r hr R
    intro he
    have hlen := numeratorChoicePath_length_ge ss (by
      intro hs
      have h := numeratorPowerChoices_length n ss hss
      rw [hs, List.length_nil] at h
      omega)
    rw [← KernelPath.close_length PositiveRetainedPowers.combine, he, List.length_nil] at hlen
    have h := numeratorPowerChoices_length n ss hss
    omega

theorem rawRetainedNumerator_originalPolynomial_relativeTrace_paths
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) {a : ℝ}
    (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (q : ℝ[X]) (hq₀ : q.coeff 0 = 0) (hq₁ : q.coeff 1 = 0) (κ : ℝ) :
    let m := fun s : PositiveRetainedPowers => (s.radialProfile ha R).symbol 0
    Integrable (fun ξ : Point d => (rescaledRealTest q.eval κ (rawRetainedClassicalValue a R ξ) : ℂ)) ∧
      originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
        (rawRetainedClassicalValue a R) q.eval κ =
        ∑ n ∈ originalPolynomialDegrees q, originalPolynomialPowerCoefficient q κ n *
          ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss *
            scalarSourceRelativeTrace Ω τ hτ
              ((numeratorChoicePath ss).close PositiveRetainedPowers.combine)
              (fun x => m x.1) Prod.snd)).sum := by
  dsimp only
  apply originalPolynomial_relativeTrace_paths Ω τ hτ (rawRetainedNumerator Ω ha R τ hτ)
    (radialThreeWeightNumerator_selfAdjoint Ω 0 (rawRetainedRootProfile ha R)
      (rawRetainedXRootProfile ha R) (rawRetainedSquareProfile ha R) τ hτ)
    (rawRetainedClassicalValue a R)
    (fun s => (s.radialProfile ha R).symbol 0)
    (fun ss => (numeratorChoicePath ss).close PositiveRetainedPowers.combine) q hq₀ hq₁ κ
  · exact fun n hn => rawRetainedNumerator_pow_trace_paths Ω hfinite ha R τ hτ n hn
  · exact fun n hn ξ => rawRetainedClassicalValue_pow_paths ha R n (by omega) ξ
  · intro n hn ss hss
    apply radialRetained_scalarFree_integrable ha R 0
    intro he
    have hlen := numeratorChoicePath_length_ge ss (by
      intro hs
      have h := numeratorPowerChoices_length n ss hss
      rw [hs, List.length_nil] at h
      omega)
    rw [← KernelPath.close_length PositiveRetainedPowers.combine, he, List.length_nil] at hlen
    have h := numeratorPowerChoices_length n ss hss
    omega

end HighDimensionalNeumannPolya
