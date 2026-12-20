module

public import HighDimensionalNeumannPolya.GaussianIntegratedMoment
public import HighDimensionalNeumannPolya.FrozenQuantumCountMeasurability

/-! Uniformity under an arbitrary probability law of the frozen
translation and central penalty. The law is held fixed in time. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ε : ℝ≥0} {q T η : ℝ}

theorem frozenTranslation_measurable :
    Measurable (fun p : OrdinaryFrozenParameters d ε => p.1.val) :=
  measurable_subtype_coe.comp measurable_fst

namespace TraceDistribution

variable (D : TraceDistribution)

def gaussianFrozenAverage (π : Measure (OrdinaryFrozenParameters d ε)) (u v t : ℝ) :=
  ∫ p, D.gaussianMean ε u v t p.1.val ∂π

theorem gaussianFrozenAverage_integral (π : Measure (OrdinaryFrozenParameters d ε))
    [IsProbabilityMeasure π] (hq : 0 < q) (hT : q ≤ T) (u v : ℝ) :
    Integrable (D.gaussianFrozenAverage π u v) (momentLaw q T) ∧
    Integrable (fun p : OrdinaryFrozenParameters d ε =>
      ∫ t, D.gaussianMean ε u v t p.1.val ∂momentLaw q T) π ∧
    (∫ t, D.gaussianFrozenAverage π u v t ∂momentLaw q T) =
      ∫ p, ∫ t, D.gaussianMean ε u v t p.1.val ∂momentLaw q T ∂π := by
  have := momentLaw_finite hq hT
  let F := fun t (p : OrdinaryFrozenParameters d ε) => D.gaussianMean ε u v t p.1.val
  have hi : Integrable (Function.uncurry F) ((momentLaw q T).prod π) :=
    D.gaussianMean_integrable ε u v measurable_fst
      ((frozenTranslation_measurable (d := d) (ε := ε)).comp measurable_snd)
  exact ⟨hi.integral_prod_left, hi.integral_prod_right, integral_integral_swap hi⟩

end TraceDistribution

namespace NormalizedDomain

theorem gaussian_average_accuracy (hq : 0 < q) (hT : q ≤ T) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ≥0, (ε : ℝ) ≤ δ →
      ∀ u v : ℝ, 1/2 ≤ u → u < v → v ≤ 2 → 1-δ ≤ u → v ≤ 1+δ →
      ∀ X : NormalizedDomain, 4 ≤ X.d → ∀ (a : ℝ) (ha : 0 < a),
      ∀ π : Measure (OrdinaryFrozenParameters X.d ε), IsProbabilityMeasure π →
        let D := X.regularizedDistribution ha (momentFloor_pos hq)
        |(∫ t, D.gaussianFrozenAverage π u v t ∂momentLaw q T) -
          X.regularized ha (cappedMoment q T)| ≤ η * X.B := by
  obtain ⟨δ, hδ, he⟩ := integrated_gaussian_accuracy hq hT hη
  refine ⟨δ, hδ, ?_⟩
  intro ε hε u v hu huv hv hu' hv' X hd a ha π hπ D
  obtain ⟨_, hi, ht⟩ := D.gaussianFrozenAverage_integral π hq hT u v
  rw [ht]
  exact abs_probability_integral_sub_le_const hi
    (Eventually.of_forall fun p => he ε hε u v hu huv hv hu' hv' X hd a ha p.1.val p.1.property)

end NormalizedDomain

end HighDimensionalNeumannPolya
