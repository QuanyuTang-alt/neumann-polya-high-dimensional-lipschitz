module

public import HighDimensionalNeumannPolya.SharpFrameMixing

/-! Averaging over the trial parameters and integrating in time, without
any regularity requirement on the choice of a probability law as a
function of the domain. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace HighDimensionalNeumannPolya

namespace NormalizedDomain

variable {a q T t u v η c : ℝ} {ε : ℝ≥0} (X : NormalizedDomain)

/-- The pointwise smooth comparison at one domain, with one joint
translation and penalty law for the entire time interval. -/
def HasFrameBound (ε : ℝ≥0) (ha : 0 < a) (hq : 0 < q) (T u v η : ℝ) : Prop :=
  ∃ π : Measure (OrdinaryFrozenParameters X.d ε), IsProbabilityMeasure π ∧
    ∀ (t : ℝ) (ht : t ∈ Icc q (2*T)),
      Integrable (X.frameStep ε ha (hq.trans_le ht.1) u v) π ∧
      (∫ p, X.frameStep ε ha (hq.trans_le ht.1) u v p ∂π) ≤ X.N - X.W + η * X.B

theorem gaussianFrozenAverage_le (ha : 0 < a) (hq : 0 < q) (ht : q ≤ t)
    (π : Measure (OrdinaryFrozenParameters X.d ε)) [IsProbabilityMeasure π]
    (hi : Integrable (X.frameStep ε ha (hq.trans_le ht) u v) π)
    (hb : (∫ p, X.frameStep ε ha (hq.trans_le ht) u v p ∂π) ≤ X.N - X.W + η * X.B)
    (hm : ∀ p : OrdinaryFrozenParameters X.d ε,
        (X.regularizedDistribution ha (momentFloor_pos hq)).gaussianMean ε u v t p.1.val ≤
          Real.exp (-t) * (X.frameStep ε ha (hq.trans_le ht) u v p + η * X.B))
    (he : X.excess < c) :
    (X.regularizedDistribution ha (momentFloor_pos hq)).gaussianFrozenAverage π u v t ≤
      Real.exp (-t) * ((c+2*η)*X.B) := by
  let D := X.regularizedDistribution ha (momentFloor_pos hq)
  have hi' := D.gaussianMean_integrable (μ := π) ε u v
    (measurable_const (a := t)) frozenTranslation_measurable
  refine (integral_mono hi' ((hi.add (integrable_const (η*X.B))).const_mul
    (Real.exp (-t))) hm).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hi (integrable_const _), integral_const, probReal_univ,
    one_smul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hN : X.N - X.W < c * X.B := (div_lt_iff₀ X.B_pos).mp he
  linarith only [hb, hN]

theorem integrated_frame_bound (ha : 0 < a) (hq : 0 < q) (hT : q ≤ T)
    (hc : 0 < c) (he : X.excess < c) (hη : 0 < η)
    (hb : X.HasFrameBound ε ha hq T u v η)
    (hm : ∀ (t : ℝ) (ht : t ∈ Icc q (2*T)) (p : OrdinaryFrozenParameters X.d ε),
        (X.regularizedDistribution ha (momentFloor_pos hq)).gaussianMean ε u v t p.1.val ≤
          Real.exp (-t) * (X.frameStep ε ha (hq.trans_le ht.1) u v p + η * X.B))
    (hg : ∀ π : Measure (OrdinaryFrozenParameters X.d ε), IsProbabilityMeasure π →
        let D := X.regularizedDistribution ha (momentFloor_pos hq)
        |(∫ t, D.gaussianFrozenAverage π u v t ∂momentLaw q T) -
          X.regularized ha (cappedMoment q T)| ≤ η * X.B) :
    X.regularized ha (cappedMoment q T) ≤ (2*c + 5*η) * X.B := by
  obtain ⟨π, hπ, hp⟩ := hb
  let D := X.regularizedDistribution ha (momentFloor_pos hq)
  have hi := (D.gaussianFrozenAverage_integral π hq hT u v).1
  have hu : (∫ t, D.gaussianFrozenAverage π u v t ∂momentLaw q T) ≤ 2 * ((c+2*η)*X.B) := by
    refine (integral_mono_ae hi ((momentLaw_exp_integrable hq hT).mul_const
      ((c+2*η)*X.B)) ?_).trans ?_
    · filter_upwards [momentLaw_supported hq hT] with t ht
      exact X.gaussianFrozenAverage_le ha hq ht.1 π (hp t ht).1 (hp t ht).2 (hm t ht) he
    · rw [integral_mul_const, momentLaw_exp hq hT]
      exact mul_le_mul_of_nonneg_right (momentMass_mem hq hT).2
        (mul_nonneg (by positivity) X.B_pos.le)
  have hl := (abs_le.mp (hg π hπ)).1
  dsimp only [D] at hu
  linarith only [hu, hl]

end NormalizedDomain

end HighDimensionalNeumannPolya
