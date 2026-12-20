module

public import HighDimensionalNeumannPolya.GaussianFrozenAverage
public import HighDimensionalNeumannPolya.OriginalSquareHaarGaussianMixing

/-! Section 2 applied to the fixed smooth threshold. The exponential
factor from the Haar to Gaussian comparison cancels exactly. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {u v q T a t η : ℝ}

theorem intervalStep_zero_jets (hu : 0 < u) (huv : u < v) :
    intervalStep u v 0 = 0 ∧ deriv (intervalStep u v) 0 = 0 ∧
      deriv (deriv (intervalStep u v)) 0 = 0 := by
  have hz : intervalStep u v =ᶠ[𝓝 0] fun _ => (0:ℝ) :=
    (eventually_lt_nhds hu).mono fun _ hx => intervalStep_zero huv hx.le
  exact ⟨hz.self_of_nhds, by rw [hz.deriv_eq, deriv_const'],
    by rw [hz.deriv.deriv_eq, deriv_const', deriv_const']⟩

namespace NormalizedDomain
variable (X : NormalizedDomain)

def frameStep (ε : ℝ≥0) (ha : 0 < a) (ht : 0 < t) (u v : ℝ)
    (p : OrdinaryFrozenParameters X.d ε) :=
  (∫ U, originalSquareSmoothFrameRelativeTrace X.Ω.domain ε ha ht p.2.property.1
    p.1.val p.1.property (intervalStep u v) U ∂frameAverage X.d).re

theorem gaussianLayer_eq (ε : ℝ≥0) (ha : 0 < a) (hq : 0 < q) (ht : q ≤ t)
    (hu : 1/2 ≤ u) (huv : u < v) (r : FrozenTranslation X.d ε) (y : Point X.d) :
    (X.regularizedDistribution ha (momentFloor_pos hq)).gaussianLayer ε u v t r.val y =
      Real.exp (-t) * (rawSquareOriginalGaussianTrace X.Ω.domain ε ha t r.val
        (intervalStep u v) y).re := by
  have hge := gaussianFrozenDenominator_ge ε ht r.val r.property y
  rw [TraceDistribution.gaussianLayer, ← gaussianFrozenDenominator_eq_add,
    X.regularizedDistribution_step ha hq hu huv hge, rawSquareOriginalGaussianTrace,
    Complex.re_ofReal_mul, X.original_relative_eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel_left]

theorem gaussianMean_eq (ε : ℝ≥0) (ha : 0 < a) (hq : 0 < q) (ht : q ≤ t)
    (hu : 1/2 ≤ u) (huv : u < v) (r : FrozenTranslation X.d ε)
    (hi : Integrable (rawSquareOriginalGaussianTrace X.Ω.domain ε ha t r.val
      (intervalStep u v)) (relativeGaussian X.d)) :
    (X.regularizedDistribution ha (momentFloor_pos hq)).gaussianMean ε u v t r.val =
      Real.exp (-t) * (∫ y, rawSquareOriginalGaussianTrace X.Ω.domain ε ha t r.val
        (intervalStep u v) y ∂relativeGaussian X.d).re := by
  have hre : (∫ y, (rawSquareOriginalGaussianTrace X.Ω.domain ε ha t r.val
      (intervalStep u v) y).re ∂relativeGaussian X.d) =
      (∫ y, rawSquareOriginalGaussianTrace X.Ω.domain ε ha t r.val
        (intervalStep u v) y ∂relativeGaussian X.d).re := integral_re hi
  rw [TraceDistribution.gaussianMean, ← hre, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (X.gaussianLayer_eq ε ha hq ht hu huv r))

theorem gaussianMean_le_frameStep (ε : ℝ≥0) (ha : 0 < a) (hq : 0 < q) (hq' : q ≤ 1)
    (hT : q ≤ T) (hu : 1/2 ≤ u) (huv : u < v) (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ X : NormalizedDomain, d₀ ≤ X.d →
      ∀ (t : ℝ) (ht : t ∈ Icc q (2*T)) (p : OrdinaryFrozenParameters X.d ε),
        (X.regularizedDistribution ha (momentFloor_pos hq)).gaussianMean ε u v t p.1.val ≤
          Real.exp (-t) * (X.frameStep ε ha (hq.trans_le ht.1) u v p + η * X.B) := by
  have hj := intervalStep_zero_jets (lt_of_lt_of_le (by norm_num) hu) huv
  obtain ⟨d₀, h⟩ := uniform_originalSquareSmooth_HaarGaussian_mixing (intervalStep_smooth u v)
    (intervalStep_compact huv) hj.1 hj.2.1 hj.2.2 ε ha hq hq' (show q ≤ 2*T by linarith) hη
  refine ⟨d₀, ?_⟩
  intro X hd t ht p
  obtain ⟨_, hi, hh⟩ := h X.d hd X.Ω.domain X.Ω.volume_lt_top X.Ω.volume_pos
    t ht.1 ht.2 p.2.val p.2.property.1 p.2.property.2 p.1.val p.1.property
  rw [X.gaussianMean_eq ε ha hq ht.1 hu huv p.1 hi, X.B_eq, frameStep]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have he := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re] at he
  linarith only [(abs_le.mp he).1]

end NormalizedDomain
end HighDimensionalNeumannPolya
