module

public import HighDimensionalNeumannPolya.HilbertRowComparison
public import HighDimensionalNeumannPolya.FiniteCommonSignDirectionalCover
public import HighDimensionalNeumannPolya.RowTable

/-! Integration of the finite counts and of their diagonal sums.
Finite-dimensionality suffices for measurability and integrability. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya

variable {P H ρ : Type} [MeasurableSpace P] {μ : Measure P} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Fintype ρ]

def negRealCount (q : Bool) (A : H →L[ℂ] H) : ℝ :=
  finiteMatrixNegativeCountWithInclusion q A

omit [FiniteDimensional ℂ H] in
theorem negRealCount_false (A : H →L[ℂ] H) : negRealCount false A = finiteMatrixNegativeCount A := rfl

theorem negRealCount_integrable (q : Bool) {A : P → H →L[ℂ] H}
    (hm : Measurable A) (ha : ∀ p, IsSelfAdjoint (A p)) :
    Integrable (fun p => negRealCount q (A p)) μ := by
  have h := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (measurable_finiteMatrixNegativeCountWithInclusion q hm ha)
  apply (integrable_const (Module.finrank ℂ H : ℝ)).mono' h.aestronglyMeasurable
  filter_upwards with p
  simp only [Function.comp_apply,Real.norm_eq_abs,Nat.abs_cast]
  exact_mod_cast finiteMatrixNegativeCountWithInclusion_le_finrank q (A p)

omit [CompleteSpace H] in
theorem finiteHilbertDiagonal_continuous :
    Continuous (fun A : ρ → H →L[ℂ] H =>
      (finiteHilbertDiagonal A : Copies ρ H →L[ℂ] Copies ρ H)) := by
  let L : (ρ → H →L[ℂ] H) →ₗ[ℂ] (Copies ρ H →L[ℂ] Copies ρ H) :=
    { toFun := fun A => finiteHilbertDiagonal A
      map_add' := by intro A B; ext x i; rfl
      map_smul' := by intro a A; ext x i; rfl }
  exact L.continuous_of_finiteDimensional

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem finiteHilbertDiagonal_sub (A B : ρ → H →L[ℂ] H) :
    finiteHilbertDiagonal (fun i => A i - B i) =
      finiteHilbertDiagonal A - finiteHilbertDiagonal B := by
  ext x i
  rfl

variable {A : ρ → P → H →L[ℂ] H} {D : Copies ρ H →L[ℂ] Copies ρ H}

omit [CompleteSpace H] in
theorem measurable_rowFamily (h : ∀ i, Measurable (A i)) :
    Measurable (rowFamily A) :=
  (finiteHilbertDiagonal_continuous (H:=H) (ρ:=ρ)).measurable.comp (Measurable.of_eval (fun i => h i))

theorem coupledCount_integrable (q : Bool) (hm : ∀ i, Measurable (A i))
    (ha : ∀ i p, IsSelfAdjoint (A i p)) (hd : IsSelfAdjoint D) :
    Integrable (fun p => negRealCount q (rowFamily A p - D)) μ :=
  negRealCount_integrable q ((measurable_rowFamily hm).sub measurable_const)
    (fun p => (finiteHilbertDiagonal_selfAdjoint (fun i => A i p) (fun i => ha i p)).sub hd)

omit [IsFiniteMeasure μ] in
theorem abs_integral_difference {f g : P → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {u : ℝ} (h : (∫ p, |f p - g p| ∂μ) ≤ u) :
    |(∫ p, f p ∂μ) - ∫ p, g p ∂μ| ≤ u := by
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (by simpa only [Real.norm_eq_abs] using h)

end HighDimensionalNeumannPolya
