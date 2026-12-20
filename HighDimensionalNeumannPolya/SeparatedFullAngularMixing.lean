module

public import HighDimensionalNeumannPolya.RetainedFullSourceApproximation

/-!
Angular mixing of the complete finite separated expansion. A single
dimension threshold works for every domain, translation and scalar
parameter. The Gaussian expression is the actual finite sum of radial
relative traces and Gaussian angular means.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceRadialListRelativeTrace (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (as : List SourceRadialLetter) : ℂ :=
  operatorTrace (sourceRadialWordOperator Ω v τ hτ as) -
    sourceRadialFreeCoefficient Ω as * ∫ ξ : Point d, scalarRadialWord v as ξ

def sourceFrameGaussianRelativeTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ) (as : List SourceFrameCompactLetter) : ℂ :=
  (gaussianAngularMean ε r (sourceFrameAngularProduct as) : ℂ) *
    sourceRadialListRelativeTrace Ω 0 τ hτ (sourceFrameRadialLetters as)

theorem uniform_sourceFiniteAngularMixing_of_length (ε : ℝ≥0)
    (as : List SourceFrameCompactLetter) (hn : 2 ≤ as.length)
    (τ : ℝ≥0) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          Integrable (sourceFrameRelativeTrace Ω 0 τ hτ ε r as) (frameAverage d) ∧
            ‖(∫ U, sourceFrameRelativeTrace Ω 0 τ hτ ε r as U ∂frameAverage d) -
              sourceFrameGaussianRelativeTrace Ω ε r τ hτ as‖ ≤
                η * relativeHeatMass Ω hfinite := by
  cases as with
  | nil => simp only [List.length_nil] at hn; omega
  | cons a as =>
    cases as with
    | nil => simp only [List.length_cons, List.length_nil] at hn; omega
    | cons b bs =>
      obtain ⟨D, hD⟩ := uniform_sourceFiniteAngularMixing (V := 0) le_rfl ε a b bs τ hτ hη
      refine ⟨D, ?_⟩
      intro d hd Ω hfinite hpos r hr
      have h := hD d hd Ω hfinite hpos r hr 0 (by norm_num)
      simpa only [Real.exp_zero, Complex.ofReal_one, mul_one,
        sourceFrameGaussianRelativeTrace, sourceRadialListRelativeTrace,
        sourceRadialRelativeTrace, sourceRadialFreeTrace, sourceFrameRadialLetters,
        List.map_cons] using h

def separatedSourceParameterBound (xs : List SeparatedSourceCoefficient) : ℝ :=
  (xs.map (fun s => (s.profile.parameter.bound : ℝ))).prod

theorem separatedSourceParameterBound_nonneg (xs : List SeparatedSourceCoefficient) :
    0 ≤ separatedSourceParameterBound xs := by
  induction xs with
  | nil => norm_num [separatedSourceParameterBound]
  | cons s xs ih =>
    exact mul_nonneg s.profile.parameter.bound.coe_nonneg ih

theorem separatedSourceParameter_norm_le (xs : List SeparatedSourceCoefficient)
    (t : ℝ) (r : Point d) :
    ‖separatedSourceParameter xs t r‖ ≤ separatedSourceParameterBound xs := by
  induction xs with
  | nil =>
    change ‖(1 : ℂ)‖ ≤ (1 : ℝ)
    rw [norm_one]
  | cons s xs ih =>
    change ‖(s.profile.parameterValue t r : ℂ) * separatedSourceParameter xs t r‖ ≤
      s.profile.parameter.bound * separatedSourceParameterBound xs
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (s.profile.parameter.norm_le_bound (t, ‖r‖ ^ 2)) ih
      (norm_nonneg _) s.profile.parameter.bound.coe_nonneg

theorem complex_list_norm_sum_le_sum {α : Type*} (xs : List α) (f : α → ℂ) :
    ‖(xs.map f).sum‖ ≤ (xs.map (fun x => ‖f x‖)).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, norm_zero, le_refl]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

def separatedFullSourceGaussianTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (gs : List SeparatedSourceGroup) : ℂ :=
  ((separatedFullSourceChoices gs).map (fun xs => separatedSourceParameter xs t r *
    sourceFrameGaussianRelativeTrace Ω ε r τ hτ (separatedSourceLetters xs))).sum

theorem uniform_separatedFullSourceAngularMixing (ε : ℝ≥0)
    (gs : List SeparatedSourceGroup) (hn : 2 ≤ gs.length)
    (τ : ℝ≥0) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          Integrable (fun U => scalarSourceRelativeTrace Ω τ hτ gs
            (fun g => separatedFrameSumSymbol g.profiles ε t r U) SeparatedSourceGroup.kind)
              (frameAverage d) ∧
            ‖(∫ U, scalarSourceRelativeTrace Ω τ hτ gs
              (fun g => separatedFrameSumSymbol g.profiles ε t r U)
                SeparatedSourceGroup.kind ∂frameAverage d) -
              separatedFullSourceGaussianTrace Ω ε t r τ hτ gs‖ ≤
                η * relativeHeatMass Ω hfinite := by
  let cs := separatedFullSourceChoices gs
  let C := (cs.map separatedSourceParameterBound).sum
  let C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hη' : 0 < η / C' := div_pos hη hC'
  let P (xs : List SeparatedSourceCoefficient) (D : ℕ) : Prop :=
    ∀ d : ℕ, D ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          Integrable (sourceFrameRelativeTrace Ω 0 τ hτ ε r (separatedSourceLetters xs))
            (frameAverage d) ∧
          ‖(∫ U, sourceFrameRelativeTrace Ω 0 τ hτ ε r (separatedSourceLetters xs) U
            ∂frameAverage d) - sourceFrameGaussianRelativeTrace Ω ε r τ hτ
              (separatedSourceLetters xs)‖ ≤ (η / C') * relativeHeatMass Ω hfinite
  have hchoices : ∀ xs ∈ cs, ∃ D, P xs D := by
    intro xs hx
    have hl : 2 ≤ (separatedSourceLetters xs).length := by
      rw [separatedFullSourceChoices_length gs xs hx]
      exact hn
    exact uniform_sourceFiniteAngularMixing_of_length ε _ hl τ hτ hη'
  obtain ⟨D, hD⟩ := exists_common_list_nat_threshold cs P
    (fun xs D E hDE h d hd => h d (hDE.trans hd)) hchoices
  refine ⟨max 4 D, ?_⟩
  intro d hd Ω hfinite hpos t r hr
  have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
  have hdD : D ≤ d := (le_max_right _ _).trans hd
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have hs (xs) (hx : xs ∈ cs) := hD xs hx d hdD Ω hfinite hpos r hr
  have hi (xs) (hx : xs ∈ cs) :
      Integrable (fun U => separatedSourceParameter xs t r *
        sourceFrameRelativeTrace Ω 0 τ hτ ε r (separatedSourceLetters xs) U) (frameAverage d) :=
    (hs xs hx).1.const_mul _
  have his := integrable_list_map_sum (frameAverage d) cs _ hi
  have he (U : OrthogonalFrame d) :=
    separatedFullSourceChoices_relativeTrace Ω hfinite ε t r τ hτ gs hn U
  have hwhole : Integrable (fun U => scalarSourceRelativeTrace Ω τ hτ gs
      (fun g => separatedFrameSumSymbol g.profiles ε t r U) SeparatedSourceGroup.kind)
      (frameAverage d) :=
    his.congr (Filter.Eventually.of_forall fun U => (he U).symm)
  refine ⟨hwhole, ?_⟩
  simp_rw [he]
  rw [integral_list_map_sum (frameAverage d) cs _ hi]
  simp_rw [integral_const_mul]
  unfold separatedFullSourceGaussianTrace
  rw [← complex_list_sum_sub]
  have hnorm (xs) (hx : xs ∈ cs) :
      ‖separatedSourceParameter xs t r *
        (∫ U, sourceFrameRelativeTrace Ω 0 τ hτ ε r (separatedSourceLetters xs) U
          ∂frameAverage d) - separatedSourceParameter xs t r *
            sourceFrameGaussianRelativeTrace Ω ε r τ hτ (separatedSourceLetters xs)‖ ≤
      separatedSourceParameterBound xs * ((η / C') * relativeHeatMass Ω hfinite) := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (separatedSourceParameter_norm_le xs t r) (hs xs hx).2
      (norm_nonneg _) (separatedSourceParameterBound_nonneg xs)
  calc
    _ ≤ _ := complex_list_norm_sum_le_sum cs _
    _ ≤ (cs.map (fun xs => separatedSourceParameterBound xs *
        ((η / C') * relativeHeatMass Ω hfinite))).sum :=
      List.sum_le_sum hnorm
    _ = C * ((η / C') * relativeHeatMass Ω hfinite) :=
      List.sum_map_mul_right cs separatedSourceParameterBound _
    _ ≤ C' * ((η / C') * relativeHeatMass Ω hfinite) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hη'.le hB)
    _ = η * relativeHeatMass Ω hfinite := by
      rw [← mul_assoc, mul_div_cancel₀ _ hC'.ne']

end HighDimensionalNeumannPolya
