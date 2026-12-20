module

public import HighDimensionalNeumannPolya.HilbertSchmidtBasis
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
Countability of orthonormal families in separable Hilbert spaces.
The actual Euclidean `L²` coefficient spaces are second-countable.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal NNReal

namespace HighDimensionalNeumannPolya

theorem orthonormal_countable {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [SeparableSpace H] {e : ι → H}
    (he : Orthonormal ℂ e) : Countable ι := by
  have hd : Pairwise (fun i j => Disjoint (Metric.ball (e i) (1 / 2 : ℝ))
      (Metric.ball (e j) (1 / 2 : ℝ))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hs : ‖e i - e j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), he.1 i, he.1 j, he.inner_eq_zero hij]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (e i - e j)]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨e i, Metric.mem_ball_self (by norm_num)⟩)

namespace ComplexNeumann

open NeumannProduct (Point)

instance {d : ℕ} : SecondCountableTopology (FreeL2 d) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

instance {d : ℕ} (R : ℝ≥0) :
    SecondCountableTopology (frequencySpace (d := d) R) := inferInstance

theorem frequency_hilbertBasis_countable {d : ℕ} {ι : Type*} (R : ℝ≥0)
    (b : HilbertBasis ι ℂ (frequencySpace (d := d) R)) : Countable ι :=
  orthonormal_countable b.orthonormal

end ComplexNeumann

end HighDimensionalNeumannPolya
