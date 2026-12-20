module

public import HighDimensionalNeumannPolya.AdmissibleGridLaw
public import HighDimensionalNeumannPolya.RowLine

/-! A scalar integral represented by conditional averages. Both
terms of a relative count may be disintegrated separately. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
variable {P : Type} [MeasurableSpace P] {μ : Measure P}

structure Averages (μ : Measure P) (F : P → ℝ) (c : ℝ) : Prop where
  integrable : Integrable F μ
  integral : (∫ p, F p ∂μ) = c

namespace Averages
variable {F G : P → ℝ} {c e M : ℝ}

theorem sub (h : Averages μ F c) (k : Averages μ G e) :
    Averages μ (fun p => F p - G p) (c - e) :=
  ⟨h.integrable.sub k.integrable,by rw [integral_sub h.integrable k.integrable,h.integral,k.integral]⟩

theorem const_mul (h : Averages μ F c) (v : ℝ) :
    Averages μ (fun p => v * F p) (v * c) :=
  ⟨h.integrable.const_mul v,by rw [integral_const_mul,h.integral]⟩

theorem congr (h : Averages μ F c) (he : ∀ᵐ p ∂μ, F p = G p) :
    Averages μ G c :=
  ⟨h.integrable.congr he,(integral_congr_ae (show F =ᵐ[μ] G from he)).symm.trans h.integral⟩

theorem bound [IsProbabilityMeasure μ] (h : Averages μ F c)
    (hb : ∀ᵐ p ∂μ, |F p| ≤ M) : |c| ≤ M := by
  rw [← h.integral]
  exact (abs_integral_le_integral_abs).trans
    ((integral_mono_ae h.integrable.abs (integrable_const M) hb).trans_eq (by simp))

end Averages

theorem frozenDensity_sign {δ σ : ℝ} (hδ : 0 < δ) (hσ : |σ| = 1) (F : ℝ → ℝ) :
    (∫ x, F x ∂densityLaw (frozenDensity δ 0)) =
      ∫ x, F (σ*x) ∂densityLaw (frozenDensity δ 0) := by
  rcases (show σ = 1 ∨ σ = -1 by
    rcases le_total 0 σ with h|h
    · exact Or.inl ((abs_of_nonneg h).symm.trans hσ)
    rw [abs_of_nonpos h] at hσ
    exact Or.inr (by linarith)) with h|h
  · simp [h]
  simp only [h,neg_one_mul]
  simp_rw [integral_densityLaw (frozenDensity_smooth _ _).continuous.measurable
    (frozenDensity_nonneg hδ 0)]
  rw [← integral_neg_eq_self (fun x => frozenDensity δ 0 x * F x)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only
    rw [show frozenDensity δ 0 (-x) = frozenDensity δ 0 x by
      simpa using frozenDensity_reflect δ 0 x])

theorem disintegrate {δ b : ℝ} (hε : 0 < (ε:ℝ))
    (s : ConditionalLaw (parametersLaw d ε) δ b)
    {F : OrdinaryFrozenParameters d ε → ℝ} (h : Integrable F (admissibleLaw d ε)) :
    Averages (parametersLaw d ε)
      (fun p => ∫ x, F (toFrozenParameter ε (s.draw p x)) ∂densityLaw (frozenDensity δ b))
      (∫ p, F p ∂admissibleLaw d ε) := by
  let := parametersLaw_probability d hε
  let := frozenDensity_probability s.positive b
  have hp : MeasurePreserving (toFrozenParameter ε) (parametersLaw d ε) (admissibleLaw d ε) :=
    ⟨toFrozenParameter_measurable _ _,rfl⟩
  have hi := hp.integrable_comp_of_integrable h
  refine ⟨(s.preserving.integrable_comp_of_integrable hi).integral_prod_left,?_⟩
  exact (s.integral hi).symm.trans
    (integral_map hp.measurable.aemeasurable h.aestronglyMeasurable).symm

end HighDimensionalNeumannPolya
