module

public import HighDimensionalNeumannPolya.RetainedFrozenRadialWords

/-!
Radial transport and full mixing for actual finite retained G words.
The original exponential shift is retained inside the Gaussian integral.
All constants and dimension thresholds precede domains and parameters.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem uniform_sourceRadialListScalarTransport_smallError {V : ℝ} (hV : 0 ≤ V)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List SourceRadialLetter) (hn : 2 ≤ xs.length)
    {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ v : ℝ, |v| ≤ V →
          ‖sourceRadialListRelativeTrace Ω v τ hτ xs -
            (Real.exp v : ℂ) * sourceRadialListRelativeTrace Ω 0 τ hτ xs‖ ≤
              η * relativeHeatMass Ω hfinite := by
  cases xs with
  | nil => simp only [List.length_nil] at hn; omega
  | cons a xs =>
    cases xs with
    | nil => simp only [List.length_cons, List.length_nil] at hn; omega
    | cons b xs =>
      obtain ⟨D, hD⟩ := uniform_sourceRadialScalarTransport_smallError hV τ hτ a b xs hη
      refine ⟨D, ?_⟩
      intro d hd Ω hfinite hpos v hv
      simpa only [sourceRadialListRelativeTrace, sourceRadialRelativeTrace,
        sourceRadialFreeTrace] using hD d hd Ω hfinite hpos v hv

theorem retainedGWordCoefficient_zero_of_high (ε : ℝ≥0) (t G : ℝ) (r y : Point d)
    (xs : List RetainedRadialCoefficient) (hne : xs ≠ [])
    (hg : G + 1 ≤ physicalRegularization ε y) :
    retainedGWordCoefficient ε t G r y xs = 0 := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    change ((retainedGBump G (physicalRegularization ε y) *
      inversePowerProfile x.powers.powers.j (gaussianFrozenDenominator ε t r y) : ℝ) : ℂ) *
        retainedGWordCoefficient ε t G r y xs = 0
    rw [retainedGBump_zero hg, zero_mul, Complex.ofReal_zero, zero_mul]

def retainedGWordTransportedTrace (Ω : Opens (Point d)) (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t R G : ℝ) (r y : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List RetainedRadialCoefficient) : ℂ :=
  retainedGWordCoefficient ε t G r y xs *
    (Real.exp (t + physicalRegularization ε y) : ℂ) *
      sourceRadialListRelativeTrace Ω 0 τ hτ (xs.map (fun s => s.radialLetter ha R))

theorem retainedGWordTransportedTrace_integrable (Ω : Opens (Point d))
    (ε : ℝ≥0) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) {t T : ℝ}
    (hδt : δ ≤ t) (htT : t ≤ T) (R G : ℝ) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedRadialCoefficient) (hne : xs ≠ []) :
    Integrable (fun y => retainedGWordTransportedTrace Ω ε ha t R G r y τ hτ xs)
      (relativeGaussian d) := by
  let C := retainedGWordCoefficientBound δ xs
  let v := fun y : Point d => t + physicalRegularization ε y
  let R₀ := sourceRadialListRelativeTrace Ω 0 τ hτ (xs.map (fun s => s.radialLetter ha R))
  have hC := retainedGWordCoefficientBound_nonneg hδ xs
  have hc := continuous_retainedGWordCoefficient ε hδ hδt G r hr xs
  have hv : Continuous v :=
    continuous_const.add (contDiff_physicalRegularization ε (n := 1)).continuous
  have hm : AEStronglyMeasurable
      (fun y => retainedGWordTransportedTrace Ω ε ha t R G r y τ hτ xs) (relativeGaussian d) :=
    ((hc.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hv))).mul
      continuous_const).aestronglyMeasurable
  have hp (y : Point d) :
      ‖retainedGWordTransportedTrace Ω ε ha t R G r y τ hτ xs‖ ≤
        C * Real.exp (T + G + 1) * ‖R₀‖ := by
    by_cases hz : retainedGWordCoefficient ε t G r y xs = 0
    · simp only [retainedGWordTransportedTrace, hz, zero_mul, norm_zero]
      positivity
    have hg : physicalRegularization ε y < G + 1 := by
      by_contra hn
      exact hz (retainedGWordCoefficient_zero_of_high ε t G r y xs hne (le_of_not_gt hn))
    have hvs : v y ≤ T + G + 1 := by dsimp only [v]; linarith only [htT, hg]
    have hcoef := retainedGWordCoefficient_norm_le ε hδ hδt G r y hr xs
    change ‖retainedGWordCoefficient ε t G r y xs * (Real.exp (v y) : ℂ) * R₀‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hcoef (Real.exp_le_exp.mpr hvs) (Real.exp_pos _).le hC) (norm_nonneg _)
  exact (integrable_const (C * Real.exp (T + G + 1) * ‖R₀‖)).mono' hm
    (Filter.Eventually.of_forall hp)

theorem uniform_retainedFrozenGWord_radialTransport (ε : ℝ≥0) {a δ R T G : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R) (hT : 0 ≤ T) (hG : 0 ≤ G)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedRadialCoefficient) (hn : 2 ≤ xs.length)
    {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, δ ≤ t → t ≤ T → ∀ r : Point d,
        (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
        let frozen (y : Point d) := scalarSourceRelativeTrace Ω τ hτ
          (xs.map (fun s => s.frameCoefficient ε R T G))
          (fun s => s.frozenOriginalSymbol ε ha hδ t r y) RetainedFrameCoefficient.kind
        let transported := fun y => retainedGWordTransportedTrace Ω ε ha t R G r y τ hτ xs
        Integrable frozen (relativeGaussian d) ∧ Integrable transported (relativeGaussian d) ∧
          ‖(∫ y, frozen y ∂relativeGaussian d) - (∫ y, transported y ∂relativeGaussian d)‖ ≤
            η * relativeHeatMass Ω hfinite := by
  let C := retainedGWordCoefficientBound δ xs
  have hC := retainedGWordCoefficientBound_nonneg hδ xs
  have hC1 : 0 < C + 1 := by linarith only [hC]
  have hζ : 0 < η / (C + 1) := div_pos hη hC1
  have hζC : C * (η / (C + 1)) ≤ η := by
    calc
      _ ≤ (C + 1) * (η / (C + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) hζ.le
      _ = η := by field_simp
  let rs := xs.map (fun s => s.radialLetter ha R)
  let fs := xs.map (fun s => s.frameCoefficient ε R T G)
  have hrs : 2 ≤ rs.length := by rw [List.length_map]; exact hn
  have hfs : 2 ≤ fs.length := by rw [List.length_map]; exact hn
  have hV : 0 ≤ T + G + 1 := by linarith only [hT, hG]
  obtain ⟨DR, hDR⟩ := uniform_sourceRadialListScalarTransport_smallError hV τ hτ rs hrs hζ
  obtain ⟨DA, hDA⟩ := uniform_retainedFullWord_originalAngularMixing ha hδ ε fs hfs τ hτ
    (by norm_num : (0 : ℝ) < 1)
  refine ⟨max 4 (max DR DA), ?_⟩
  intro d hd Ω hfinite hpos t hδt htT r hr
  let frozen (y : Point d) := scalarSourceRelativeTrace Ω τ hτ fs
    (fun s => s.frozenOriginalSymbol ε ha hδ t r y) RetainedFrameCoefficient.kind
  let transported := fun y => retainedGWordTransportedTrace Ω ε ha t R G r y τ hτ xs
  have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
  have hdR : DR ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hdA : DA ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have hne : xs ≠ [] := by intro h; rw [h, List.length_nil] at hn; omega
  have hiF : Integrable frozen (relativeGaussian d) := (hDA d hdA Ω hfinite hpos t r hr).2.1
  have hiT : Integrable transported (relativeGaussian d) :=
    retainedGWordTransportedTrace_integrable Ω ε ha hδ hδt htT R G r hr τ hτ xs hne
  have hp (y : Point d) : ‖frozen y - transported y‖ ≤ η * relativeHeatMass Ω hfinite := by
    have he := retainedFrozenGWord_eq_shiftedRadial Ω hfinite ε ha hδ hR hT hG hδt htT
      r y hr τ hτ xs hn
    change ‖scalarSourceRelativeTrace Ω τ hτ fs _ _ - _‖ ≤ _
    rw [he]
    by_cases hz : retainedGWordCoefficient ε t G r y xs = 0
    · simp only [transported, retainedGWordTransportedTrace, hz, zero_mul, sub_self, norm_zero]
      exact mul_nonneg hη.le hB
    have hg : physicalRegularization ε y < G + 1 := by
      by_contra hn
      exact hz (retainedGWordCoefficient_zero_of_high ε t G r y xs hne (le_of_not_gt hn))
    have hgn : 0 ≤ physicalRegularization ε y :=
      regularization_nonneg ε (momentumToFrequency y)
    have hv : |t + physicalRegularization ε y| ≤ T + G + 1 := by
      rw [abs_of_nonneg (by linarith only [hδ, hδt, hgn])]
      linarith only [htT, hg]
    have hm := hDR d hdR Ω hfinite hpos (t + physicalRegularization ε y) hv
    have hc := retainedGWordCoefficient_norm_le ε hδ hδt G r y hr xs
    change ‖retainedGWordCoefficient ε t G r y xs *
      sourceRadialListRelativeTrace Ω (t + physicalRegularization ε y) τ hτ rs -
        retainedGWordCoefficient ε t G r y xs * (Real.exp (t + physicalRegularization ε y) : ℂ) *
          sourceRadialListRelativeTrace Ω 0 τ hτ rs‖ ≤ _
    rw [mul_assoc, ← mul_sub, norm_mul]
    calc
      _ ≤ C * ((η / (C + 1)) * relativeHeatMass Ω hfinite) :=
        mul_le_mul hc hm (norm_nonneg _) hC
      _ = (C * (η / (C + 1))) * relativeHeatMass Ω hfinite := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hζC hB
  have hi := hiF.sub hiT
  have hb : (∫ y, ‖frozen y - transported y‖ ∂relativeGaussian d) ≤
      η * relativeHeatMass Ω hfinite := by
    have h := integral_mono hi.norm (integrable_const _) hp
    simpa only [Pi.sub_apply, integral_const, probReal_univ, one_smul] using h
  refine ⟨hiF, hiT, ?_⟩
  rw [← integral_sub hiF hiT]
  exact (norm_integral_le_integral_norm _).trans hb

theorem uniform_retainedGWord_originalMixing (ε : ℝ≥0) {a δ R T G : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R) (hT : 0 ≤ T) (hG : 0 ≤ G)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedRadialCoefficient) (hn : 2 ≤ xs.length)
    {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, δ ≤ t → t ≤ T → ∀ r : Point d,
        (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
        let original (U : OrthogonalFrame d) := scalarSourceRelativeTrace Ω τ hτ
          (xs.map (fun s => s.frameCoefficient ε R T G))
          (fun s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind
        let transported := fun y => retainedGWordTransportedTrace Ω ε ha t R G r y τ hτ xs
        Integrable original (frameAverage d) ∧ Integrable transported (relativeGaussian d) ∧
          ‖(∫ U, original U ∂frameAverage d) - (∫ y, transported y ∂relativeGaussian d)‖ ≤
            η * relativeHeatMass Ω hfinite := by
  let fs := xs.map (fun s => s.frameCoefficient ε R T G)
  have hfs : 2 ≤ fs.length := by rw [List.length_map]; exact hn
  obtain ⟨DA, hA⟩ := uniform_retainedFullWord_originalAngularMixing ha hδ ε fs hfs τ hτ
    (half_pos hη)
  obtain ⟨DR, hR⟩ := uniform_retainedFrozenGWord_radialTransport ε ha hδ hR hT hG τ hτ
    xs hn (half_pos hη)
  refine ⟨max DA DR, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT r hr
  let original (U : OrthogonalFrame d) := scalarSourceRelativeTrace Ω τ hτ fs
    (fun s => s.originalSymbol ε ha hδ t r U) RetainedFrameCoefficient.kind
  let frozen (y : Point d) := scalarSourceRelativeTrace Ω τ hτ fs
    (fun s => s.frozenOriginalSymbol ε ha hδ t r y) RetainedFrameCoefficient.kind
  let transported := fun y => retainedGWordTransportedTrace Ω ε ha t R G r y τ hτ xs
  have ha := hA d ((le_max_left _ _).trans hd) Ω hfinite hpos t r hr
  have hr := hR d ((le_max_right _ _).trans hd) Ω hfinite hpos t hδt htT r hr
  refine ⟨ha.1, hr.2.1, ?_⟩
  calc
    _ = ‖((∫ U, original U ∂frameAverage d) - (∫ y, frozen y ∂relativeGaussian d)) +
        ((∫ y, frozen y ∂relativeGaussian d) - (∫ y, transported y ∂relativeGaussian d))‖ := by
      congr 1
      ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ (η / 2) * relativeHeatMass Ω hfinite + (η / 2) * relativeHeatMass Ω hfinite :=
      add_le_add ha.2.2 hr.2.2
    _ = _ := by ring

end HighDimensionalNeumannPolya
