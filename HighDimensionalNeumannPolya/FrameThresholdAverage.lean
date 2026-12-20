module

public import HighDimensionalNeumannPolya.FrameCountIntegral

/-! Threshold averaging at a fixed frame under the actual frozen
law. The majorant may depend on the domain and frame. -/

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
namespace NormalizedDomain
variable (X : NormalizedDomain) {a u v : ℝ} (ε : ℝ≥0) (ha : 0 < a) (ht : 0 < t)
  (p : OrdinaryFrozenParameters X.d ε) (U : OrthogonalFrame X.d)

theorem smoothed_measurable (hu : 1/2 ≤ u) (huv : u < v) :
    Measurable (fun z : OrdinaryFrozenParameters X.d ε × OrthogonalFrame X.d =>
      X.smoothed ε ha ht u v z.1 z.2) := by
  let := intervalLaw_probability huv
  have h : Measurable (fun z : (OrdinaryFrozenParameters X.d ε × OrthogonalFrame X.d) × ℝ =>
      X.sample ε ha ht z.1.1 z.1.2 (max (1/2) z.2)) :=
    X.sample_measurable ε ha ht (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) (measurable_const.max measurable_snd)
      (fun _ => le_max_left _ _)
  simp_rw [X.smoothed_eq ε ha ht _ _ hu huv]
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem relative_one_le (hε : 0 < (ε:ℝ))
    (hp : 8 ≤ X.p) (hpε : 256 * (ε:ℝ)^2 ≤ X.p) (hat : a ≤ t) :
    (X.unity.rotate U).relativeCount ε ha ht 1 ≤ X.N - X.W := by
  let := admissibleLaw_probability X.d hε
  have h := X.sample_average ε ha ht U hε (s:=1) (by norm_num)
  rw [← h.integral]
  refine (integral_mono h.integrable (integrable_const (X.N-X.W)) (fun p => ?_)).trans_eq (by simp)
  rw [X.sample_eq ε ha ht p U (by norm_num)]
  exact X.frameDistribution_one ε ha ht p U hp hpε hat

set_option maxHeartbeats 600000 in
theorem smoothed_le (hε : 0 < (ε:ℝ)) (hu : 1/2 ≤ u) (huv : u < v) {M : ℝ}
    (hb : ∀ s ∈ Icc u v, (X.unity.rotate U).relativeCount ε ha ht s ≤ M) :
    (∫ p, X.smoothed ε ha ht u v p U ∂admissibleLaw X.d ε) ≤ M := by
  let := admissibleLaw_probability X.d hε
  let := intervalLaw_probability huv
  let F := fun (p : OrdinaryFrozenParameters X.d ε) (s : ℝ) =>
    X.sample ε ha ht p U (max (1/2) s)
  have hm : Measurable (Function.uncurry F) :=
    X.sample_measurable ε ha ht measurable_fst measurable_const (measurable_const.max measurable_snd)
      (fun _ => le_max_left _ _)
  have hi : Integrable (Function.uncurry F) ((admissibleLaw X.d ε).prod (intervalLaw u v)) :=
    (integrable_const (X.countCap ε ha ht U)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun z => X.sample_le _ _ _ _ _ (le_max_left _ _))
  simp_rw [X.smoothed_eq ε ha ht _ _ hu huv]
  rw [integral_integral_swap (f:=F) hi]
  refine (integral_mono_ae hi.integral_prod_right (integrable_const M) ?_).trans_eq (by simp)
  filter_upwards [intervalLaw_supported huv] with s hs
  have hl := hu.trans hs.1
  change (∫ p, X.sample ε ha ht p U (max (1/2) s) ∂admissibleLaw X.d ε) ≤ M
  rw [max_eq_right hl,(X.sample_average ε ha ht U hε hl).integral]
  exact hb s hs

end NormalizedDomain
end HighDimensionalNeumannPolya
