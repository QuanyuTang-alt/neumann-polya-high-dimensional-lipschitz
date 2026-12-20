module

public import HighDimensionalNeumannPolya.RetainedGaussianWordTail
public import HighDimensionalNeumannPolya.OriginalPolynomialWordIdentification

/-!
One angular cutoff and one dimension threshold for an entire finite
weighted family. For the actual polynomial family, the untruncated
Gaussian trace is exactly the original radial polynomial test.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def retainedRawFamilyGaussianTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a : ℝ} (ha : 0 < a) (t R : ℝ) (r : Point d)
    (τ : ℝ≥0) (hτ : 0 < τ) (ws : List (ℂ × List RetainedRadialCoefficient))
    (y : Point d) : ℂ :=
  (ws.map (fun w => w.1 * retainedRawWordGaussianTrace Ω ε ha t R r y τ hτ w.2)).sum

theorem uniform_retainedGaussianFamily_cutoff_removal (ε : ℝ≥0) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (R T : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (ws : List (ℂ × List RetainedRadialCoefficient)) (hws : ∀ w ∈ ws, 2 ≤ w.2.length)
    {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, δ ≤ t → t ≤ T → ∀ r : Point d,
            (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
              Integrable (retainedRawFamilyGaussianTrace Ω ε ha t R r τ hτ ws)
                (relativeGaussian d) ∧
              Integrable (retainedGFamilyTransportedTrace Ω ε ha t R G r τ hτ ws)
                (relativeGaussian d) ∧
              ‖(∫ y, retainedRawFamilyGaussianTrace Ω ε ha t R r τ hτ ws y ∂relativeGaussian d) -
                (∫ y, retainedGFamilyTransportedTrace Ω ε ha t R G r τ hτ ws y ∂relativeGaussian d)‖ ≤
                  η * relativeHeatMass Ω hfinite := by
  induction ws generalizing η with
  | nil =>
    refine ⟨0, le_rfl, 4, ?_⟩
    intro G _ d hd Ω hfinite hpos t _ _ r _
    simp only [retainedRawFamilyGaussianTrace, retainedGFamilyTransportedTrace,
      List.map_nil, List.sum_nil, integral_zero, sub_self, norm_zero]
    exact ⟨integrable_zero _ _ _, integrable_zero _ _ _,
      mul_nonneg hη.le (relativeHeatMass_nonneg Ω hfinite hpos hd)⟩
  | cons w ws ih =>
    let ζ := η / (2 * (‖w.1‖ + 1))
    have hζ : 0 < ζ := div_pos hη (by positivity)
    obtain ⟨GS, hGS, DS, hDS⟩ := uniform_retainedGaussianWord_cutoff_removal ε ha hδ
      R T τ hτ w.2 (hws w List.mem_cons_self) hζ
    obtain ⟨GT, hGT, DT, hDT⟩ := ih (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (half_pos hη)
    refine ⟨max GS GT, hGS.trans (le_max_left _ _), max 4 (max DS DT), ?_⟩
    intro G hG d hd Ω hfinite hpos t hδt htT r hr
    have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
    have hds : DS ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
    have hdt : DT ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
    have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
    have hs := hDS G ((le_max_left _ _).trans hG) d hds Ω hfinite hpos t hδt htT r hr
    have ht := hDT G ((le_max_right _ _).trans hG) d hdt Ω hfinite hpos t hδt htT r hr
    let raw := fun y : Point d => retainedRawWordGaussianTrace Ω ε ha t R r y τ hτ w.2
    let truncated := fun y : Point d => retainedGWordTransportedTrace Ω ε ha t R G r y τ hτ w.2
    have hiR : Integrable (fun y => w.1 * raw y) (relativeGaussian d) := hs.1.const_mul _
    have hiG : Integrable (fun y => w.1 * truncated y) (relativeGaussian d) := hs.2.1.const_mul _
    have hcoef : ‖w.1‖ * ζ ≤ η / 2 := by
      have hp : 0 < ‖w.1‖ + 1 := by positivity
      dsimp only [ζ]
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      calc
        _ = ‖w.1‖ / (‖w.1‖ + 1) * η := by field_simp
        _ ≤ 1 * η := mul_le_mul_of_nonneg_right
          ((div_le_one hp).mpr (by linarith)) hη.le
        _ = η := one_mul η
    have hsingle :
        ‖w.1 * (∫ y, raw y ∂relativeGaussian d) -
          w.1 * (∫ y, truncated y ∂relativeGaussian d)‖ ≤
            (η / 2) * relativeHeatMass Ω hfinite := by
      rw [← mul_sub, norm_mul]
      calc
        _ ≤ ‖w.1‖ * (ζ * relativeHeatMass Ω hfinite) :=
          mul_le_mul_of_nonneg_left hs.2.2.2 (norm_nonneg _)
        _ = (‖w.1‖ * ζ) * relativeHeatMass Ω hfinite := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hB
    change Integrable (fun y => w.1 * raw y +
        retainedRawFamilyGaussianTrace Ω ε ha t R r τ hτ ws y) (relativeGaussian d) ∧
      Integrable (fun y => w.1 * truncated y +
        retainedGFamilyTransportedTrace Ω ε ha t R G r τ hτ ws y) (relativeGaussian d) ∧ _
    refine ⟨hiR.add ht.1, hiG.add ht.2.1, ?_⟩
    change ‖(∫ y, w.1 * raw y + retainedRawFamilyGaussianTrace Ω ε ha t R r τ hτ ws y
        ∂relativeGaussian d) -
      (∫ y, w.1 * truncated y + retainedGFamilyTransportedTrace Ω ε ha t R G r τ hτ ws y
        ∂relativeGaussian d)‖ ≤ _
    rw [integral_add hiR ht.1, integral_add hiG ht.2.1,
      integral_const_mul, integral_const_mul]
    have he (a b c e : ℂ) : (a + b) - (c + e) = (a - c) + (b - e) := by ring
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add hsingle ht.2.2).trans_eq (by ring))

theorem numeratorPowerChoices_rawWordCoefficient (ε : ℝ≥0) (t : ℝ)
    (r y : Point d) (n : ℕ) (hn : 0 < n) (ss : List NumeratorPathKind)
    (hss : ss ∈ numeratorPowerChoices n) :
    retainedRawWordCoefficient ε t r y (numeratorChoiceLetters ss) =
      ((gaussianFrozenDenominator ε t r y)⁻¹ : ℂ) ^ (2 * n) := by
  rw [retainedRawWordCoefficient, numeratorPowerChoices_denominatorDegree n hn ss hss]
  simp only [Complex.ofReal_inv]

theorem originalPolynomialRawFamilyGaussian_eq
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t R : ℝ) (r y : Point d)
    (τ : ℝ≥0) (hτ : 0 < τ) (q : ℝ[X]) (hq₀ : q.coeff 0 = 0)
    (hq₁ : q.coeff 1 = 0) (κ : ℝ) :
    retainedRawFamilyGaussianTrace Ω ε ha t R r τ hτ
      (originalPolynomialWordFamily q κ) y =
      (Real.exp (t + physicalRegularization ε y) : ℂ) *
        originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
          (rawRetainedClassicalValue a R) q.eval (κ * gaussianFrozenDenominator ε t r y) := by
  rw [rawRetainedNumerator_originalPolynomial_relativeTrace_family Ω hfinite ha R τ hτ q hq₀ hq₁]
  unfold retainedRawFamilyGaussianTrace retainedRawFamilyRelativeTrace
  rw [originalPolynomialWordFamily_sum q κ (fun xs =>
    retainedRawWordGaussianTrace Ω ε ha t R r y τ hτ xs),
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
  rw [retainedRawWordGaussianTrace, numeratorPowerChoices_rawWordCoefficient ε t r y n
    (by omega) ss hss]
  have hc := originalPolynomialPowerCoefficient_mul_inverse q κ
    (gaussianFrozenDenominator ε t r y) n
  calc
    _ = (Real.exp (t + physicalRegularization ε y) : ℂ) *
      (originalPolynomialPowerCoefficient q κ n *
        ((gaussianFrozenDenominator ε t r y)⁻¹ : ℂ) ^ (2 * n)) *
      (numeratorChoiceCoefficient ss * sourceRadialListRelativeTrace Ω 0 τ hτ
        ((numeratorChoiceLetters ss).map (fun s => s.radialLetter ha R))) := by ring
    _ = _ := by rw [hc]; ring

theorem uniform_originalPolynomialGaussian_cutoff_removal (ε : ℝ≥0) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (R T : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (q : ℝ[X]) (hq₀ : q.coeff 0 = 0) (hq₁ : q.coeff 1 = 0) (κ : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, δ ≤ t → t ≤ T → ∀ r : Point d,
            (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
              let original := fun y : Point d => (Real.exp (t + physicalRegularization ε y) : ℂ) *
                originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
                  (rawRetainedClassicalValue a R) q.eval (κ * gaussianFrozenDenominator ε t r y)
              Integrable original (relativeGaussian d) ∧
              Integrable (retainedGFamilyTransportedTrace Ω ε ha t R G r τ hτ
                (originalPolynomialWordFamily q κ)) (relativeGaussian d) ∧
              ‖(∫ y, original y ∂relativeGaussian d) -
                (∫ y, retainedGFamilyTransportedTrace Ω ε ha t R G r τ hτ
                  (originalPolynomialWordFamily q κ) y ∂relativeGaussian d)‖ ≤
                    η * relativeHeatMass Ω hfinite := by
  obtain ⟨G₀, hG₀, D, hD⟩ := uniform_retainedGaussianFamily_cutoff_removal ε ha hδ R T τ hτ
    (originalPolynomialWordFamily q κ) (originalPolynomialWordFamily_length q κ) hη
  refine ⟨G₀, hG₀, D, ?_⟩
  intro G hG d hd Ω hfinite hpos t hδt htT r hr
  have h := hD G hG d hd Ω hfinite hpos t hδt htT r hr
  have he : retainedRawFamilyGaussianTrace Ω ε ha t R r τ hτ
      (originalPolynomialWordFamily q κ) =
      fun y => (Real.exp (t + physicalRegularization ε y) : ℂ) *
        originalTestRelativeTrace Ω (rawRetainedNumerator Ω ha R τ hτ)
          (rawRetainedClassicalValue a R) q.eval (κ * gaussianFrozenDenominator ε t r y) := by
    funext y
    exact originalPolynomialRawFamilyGaussian_eq Ω hfinite ε ha t R r y τ hτ q hq₀ hq₁ κ
  rw [he] at h
  exact h

end HighDimensionalNeumannPolya
