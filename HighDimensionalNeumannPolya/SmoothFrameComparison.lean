module

public import HighDimensionalNeumannPolya.MeanFrameComparison

/-! The unconditional smooth comparison used in the moment argument.
The frozen law is the same for the whole interval of trial times. -/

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
variable {a δ T : ℝ}
open scoped ContDiff
open AngularCountRow

theorem smoothFrameComparison : SmoothFrameComparison := by
  intro q T η ρ hq hq' hT hη hρ
  let a := min q (ρ/2)
  let ε : ℝ≥0 := ⟨min (q/1000) ρ,by positivity⟩
  have ha : 0 < a := lt_min hq (half_pos hρ)
  have haq : a ≤ q := min_le_left _ _
  have haρ : a < ρ := (min_le_right _ _).trans_lt (by linarith)
  have he : (ε:ℝ) ≤ q/1000 := min_le_left _ _
  have hqT : q ≤ 2*T := by linarith
  have b : AngularRange ε a q (2*T) :=
    ⟨lt_min (by positivity) hρ,by linarith,he,ha,by linarith,hq,by linarith⟩
  obtain ⟨v,hv,hv₂,hvρ,D,hD⟩ := b.mean_frame haq hη hρ
  have hu : (1:ℝ)/2 ≤ 1 := by norm_num
  obtain ⟨D',hD'⟩ := NormalizedDomain.eventual_frame_bound ε ha b.positive hq hqT hu hv η
  refine ⟨a,ha,haρ,ε,min_le_right _ _,1,v,hu,hv,hv₂.le,by linarith,hvρ,max D D',?_⟩
  intro X hX
  exact hD' X ((le_max_right _ _).trans hX) (hD X ((le_max_left _ _).trans hX))

theorem sharpGoal_of_smallVarianceTail (ht : SmallVarianceTail) : SharpGoal :=
  sharpGoal_of_frame_and_tail smoothFrameComparison ht

end HighDimensionalNeumannPolya
