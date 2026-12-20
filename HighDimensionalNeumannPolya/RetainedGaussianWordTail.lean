module

public import HighDimensionalNeumannPolya.GaussianHighRegularizationTail
public import HighDimensionalNeumannPolya.SourceRadialUniformBounds
public import HighDimensionalNeumannPolya.RetainedPathDenominators

/-!
Removal of the angular cutoff from one actual transported retained word.
The raw cofactor retains the total denominator degree, and the removed
cofactor retains the cutoff to the actual word length.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def retainedRawWordCoefficient (ε : ℝ≥0) (t : ℝ) (r y : Point d)
    (xs : List RetainedRadialCoefficient) : ℂ :=
  (((gaussianFrozenDenominator ε t r y)⁻¹ : ℝ) : ℂ) ^
    (xs.map (fun s => s.powers.powers.j)).sum

theorem retainedGWordCoefficient_eq_raw (ε : ℝ≥0) (t G : ℝ) (r y : Point d)
    (xs : List RetainedRadialCoefficient) (hg : physicalRegularization ε y ≤ G) :
    retainedGWordCoefficient ε t G r y xs = retainedRawWordCoefficient ε t r y xs := by
  rw [retainedGWordCoefficient_eq_cutoff_pow, retainedGBump_one hg, Complex.ofReal_one,
    one_pow, one_mul]
  simp only [retainedRawWordCoefficient, Complex.ofReal_inv]

def retainedRawWordCoefficientBound (δ : ℝ) (xs : List RetainedRadialCoefficient) : ℝ :=
  δ⁻¹ ^ (xs.map (fun s => s.powers.powers.j)).sum

theorem retainedGWordCoefficientBound_eq_raw (δ : ℝ)
    (xs : List RetainedRadialCoefficient) :
    retainedGWordCoefficientBound δ xs = retainedRawWordCoefficientBound δ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change δ⁻¹ ^ x.powers.powers.j * retainedGWordCoefficientBound δ xs =
      δ⁻¹ ^ (x.powers.powers.j + (xs.map (fun s => s.powers.powers.j)).sum)
    rw [ih, pow_add]
    rfl

theorem retainedRawWordCoefficient_norm_le (ε : ℝ≥0) {δ t : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (r y : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (xs : List RetainedRadialCoefficient) :
    ‖retainedRawWordCoefficient ε t r y xs‖ ≤ retainedRawWordCoefficientBound δ xs := by
  have hD := gaussianFrozenDenominator_ge ε hδt r hr y
  have hi : (gaussianFrozenDenominator ε t r y)⁻¹ ≤ δ⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hδ hD
  rw [retainedRawWordCoefficient, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (hδ.trans_le hD).le)]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (hδ.trans_le hD).le) hi _

theorem continuous_retainedRawWordCoefficient (ε : ℝ≥0) {δ t : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (xs : List RetainedRadialCoefficient) :
    Continuous (fun y : Point d => retainedRawWordCoefficient ε t r y xs) := by
  unfold retainedRawWordCoefficient
  exact (Complex.continuous_ofReal.comp
    ((continuous_gaussianFrozenDenominator ε t r).inv₀
      (fun y => (hδ.trans_le (gaussianFrozenDenominator_ge ε hδt r hr y)).ne'))).pow _

def retainedRawWordGaussianTrace (Ω : Opens (Point d)) (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t R : ℝ) (r y : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List RetainedRadialCoefficient) : ℂ :=
  retainedRawWordCoefficient ε t r y xs *
    (Real.exp (t + physicalRegularization ε y) : ℂ) *
      sourceRadialListRelativeTrace Ω 0 τ hτ (xs.map (fun s => s.radialLetter ha R))

theorem uniform_retainedRawWordGaussianTrace_integrable (ε : ℝ≥0) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List RetainedRadialCoefficient) (hn : 2 ≤ xs.length) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ _hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, δ ≤ t → ∀ r : Point d,
          (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
            Integrable (fun y => retainedRawWordGaussianTrace Ω ε ha t R r y τ hτ xs)
              (relativeGaussian d) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_sourceRadialListRelativeTrace_bound τ hτ
    (xs.map (fun s => s.radialLetter ha R)) (by simpa only [List.length_map] using hn)
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt r hr
  let S := sourceRadialListRelativeTrace Ω 0 τ hτ (xs.map (fun s => s.radialLetter ha R))
  let C := retainedRawWordCoefficientBound δ xs
  have hC : 0 ≤ C := pow_nonneg (inv_nonneg.mpr hδ.le) _
  have hs : ‖S‖ ≤ K * relativeHeatMass Ω hfinite :=
    hD d ((le_max_left D 4).trans hd) Ω hfinite hpos
  have hm : AEStronglyMeasurable (fun y => retainedRawWordCoefficient ε t r y xs * S)
      (relativeGaussian d) :=
    ((continuous_retainedRawWordCoefficient ε hδ hδt r hr xs).mul continuous_const).aestronglyMeasurable
  have hb (y : Point d) : ‖retainedRawWordCoefficient ε t r y xs * S‖ ≤
      (C * K) * relativeHeatMass Ω hfinite := by
    rw [norm_mul]
    exact (mul_le_mul (retainedRawWordCoefficient_norm_le ε hδ hδt r y hr xs)
      hs (norm_nonneg _) hC).trans_eq (by ring)
  have hi := (gaussianFrozenError_weighted_integral_le ε (t := t) (T := t) le_rfl (mul_nonneg hC hK)
    (relativeHeatMass_nonneg Ω hfinite hpos ((le_max_right D 4).trans hd)) hm hb).1
  simpa only [S, physicalRegularization, retainedRawWordGaussianTrace, mul_left_comm,
    mul_assoc] using hi

theorem uniform_retainedGaussianWord_cutoff_removal (ε : ℝ≥0) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (R T : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List RetainedRadialCoefficient) (hn : 2 ≤ xs.length) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, δ ≤ t → t ≤ T → ∀ r : Point d,
            (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
              Integrable (fun y => retainedRawWordGaussianTrace Ω ε ha t R r y τ hτ xs)
                (relativeGaussian d) ∧
              Integrable (fun y => retainedGWordTransportedTrace Ω ε ha t R G r y τ hτ xs)
                (relativeGaussian d) ∧
              (∫ y, ‖retainedRawWordGaussianTrace Ω ε ha t R r y τ hτ xs -
                retainedGWordTransportedTrace Ω ε ha t R G r y τ hτ xs‖ ∂relativeGaussian d) ≤
                  η * relativeHeatMass Ω hfinite ∧
              ‖(∫ y, retainedRawWordGaussianTrace Ω ε ha t R r y τ hτ xs ∂relativeGaussian d) -
                (∫ y, retainedGWordTransportedTrace Ω ε ha t R G r y τ hτ xs ∂relativeGaussian d)‖ ≤
                  η * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, D, hD⟩ := uniform_sourceRadialListRelativeTrace_bound τ hτ
    (xs.map (fun s => s.radialLetter ha R)) (by simpa only [List.length_map] using hn)
  let C := retainedRawWordCoefficientBound δ xs
  have hC : 0 ≤ C := pow_nonneg (inv_nonneg.mpr hδ.le) _
  obtain ⟨G₀, hG₀, hGtail⟩ := exists_gaussianHighRegularization_tail_accuracy ε T (2 * C * K)
    (by positivity) hη
  obtain ⟨DI, hDI⟩ := uniform_retainedRawWordGaussianTrace_integrable ε ha hδ R τ hτ xs hn
  refine ⟨G₀, hG₀, max 4 (max D DI), ?_⟩
  intro G hG d hd Ω hfinite hpos t hδt htT r hr
  have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
  have hdD : D ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hdI : DI ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  let S := sourceRadialListRelativeTrace Ω 0 τ hτ (xs.map (fun s => s.radialLetter ha R))
  let F := fun y : Point d =>
    (retainedRawWordCoefficient ε t r y xs - retainedGWordCoefficient ε t G r y xs) * S
  have hm : AEStronglyMeasurable F (relativeGaussian d) :=
    (((continuous_retainedRawWordCoefficient ε hδ hδt r hr xs).sub
      (continuous_retainedGWordCoefficient ε hδ hδt G r hr xs)).mul continuous_const).aestronglyMeasurable
  have hb (y : Point d) : ‖F y‖ ≤ (2 * C * K) * relativeHeatMass Ω hfinite := by
    have hcR := retainedRawWordCoefficient_norm_le ε hδ hδt r y hr xs
    have hcG := retainedGWordCoefficient_norm_le ε hδ hδt G r y hr xs
    rw [retainedGWordCoefficientBound_eq_raw] at hcG
    have hc : ‖retainedRawWordCoefficient ε t r y xs -
        retainedGWordCoefficient ε t G r y xs‖ ≤ 2 * C :=
      (norm_sub_le _ _).trans ((add_le_add hcR hcG).trans_eq (by dsimp only [C]; ring))
    have hs := hD d hdD Ω hfinite hpos
    change ‖(_ - _) * S‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul hc hs (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ht := hGtail G hG d (relativeHeatMass Ω hfinite) hB t htT F hm hb
  have he (y : Point d) :
      retainedRawWordGaussianTrace Ω ε ha t R r y τ hτ xs -
        retainedGWordTransportedTrace Ω ε ha t R G r y τ hτ xs =
      (gaussianHighRegularizationRegion ε G).indicator
        (fun y => (Real.exp (t + physicalRegularization ε y) : ℂ) * F y) y := by
    by_cases hy : y ∈ gaussianHighRegularizationRegion ε G
    · rw [indicator_of_mem hy]
      dsimp only [retainedRawWordGaussianTrace, retainedGWordTransportedTrace, F, S]
      ring
    · have hg : physicalRegularization ε y ≤ G := le_of_not_gt hy
      rw [indicator_of_notMem hy, retainedRawWordGaussianTrace, retainedGWordTransportedTrace,
        retainedGWordCoefficient_eq_raw ε t G r y xs hg, sub_self]
  have hiR := hDI d hdI Ω hfinite hpos t hδt r hr
  have hne : xs ≠ [] := by intro h; rw [h, List.length_nil] at hn; omega
  have hiG := retainedGWordTransportedTrace_integrable Ω ε ha hδ hδt htT R G r hr τ hτ xs hne
  refine ⟨hiR, hiG, ?_, ?_⟩
  · simp_rw [he]
    exact ht.2.1
  · rw [← integral_sub hiR hiG]
    simp_rw [he]
    exact ht.2.2

end HighDimensionalNeumannPolya
