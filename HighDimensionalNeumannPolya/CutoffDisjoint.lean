module

public import HighDimensionalNeumannPolya.RigidCutoff
public import HighDimensionalNeumannPolya.StrictFormPair

/-! Both terms in the Neumann form split on our pair of cutoff
spaces, including the full weak product gradient. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open NeumannProduct (Similarity)
open Filter
variable {Ω Ω' : Opens (Point d)} {L L' α α' t p : ℝ} {f g : Point d → ℝ}

def SeparatedCutoffs (f g : Point d → ℝ) : Prop :=
  ∀ x, (f x = 0 ∧ _root_.gradient f x = 0) ∨ (g x = 0 ∧ _root_.gradient g x = 0)

namespace ComplexNeumann

theorem positiveForm_add_orthogonal (u v : Sobolev Ω)
    (h : mass u v = 0) (k : energy u v = 0) :
    positiveForm p (u+v) = positiveForm p u + positiveForm p v := by
  unfold mass at h
  unfold energy at k
  simp only [positiveForm,mass,energy,map_add,inner_add_left,inner_add_right,h,k,
    inner_eq_zero_symm.mp h,inner_eq_zero_symm.mp k,Complex.add_re,Complex.zero_re]
  ring

end ComplexNeumann

variable (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
  (hg : SpatialCutoffAdmissible Ω L' α' g) (hL' : 0 ≤ L')

set_option maxHeartbeats 1000000 in
theorem SeparatedCutoffs.add_form (h : SeparatedCutoffs f g)
    (u v : Sobolev (⊤ : Opens (Point d))) :
    positiveForm p (wholeSpaceCutoffTrialLinear hf hL u + wholeSpaceCutoffTrialLinear hg hL' v) =
    wholeSpaceCutoffForm hf hL p u + wholeSpaceCutoffForm hg hL' p v := by
  apply positiveForm_add_orthogonal
  · rw [mass,MeasureTheory.L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [wholeSpaceCutoffTrialLinear_value_coeFn hf hL u,
      wholeSpaceCutoffTrialLinear_value_coeFn hg hL' v] with x hx hy
    rw [hx,hy]
    rcases h x with ha | hb
    · simp [ha.1]
    · simp [hb.1]
  rw [energy,PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [wholeSpaceCutoffTrialLinear_gradient_coeFn hf hL u i,
    wholeSpaceCutoffTrialLinear_gradient_coeFn hg hL' v i] with x hx hy
  rw [hx,hy]
  rcases h x with ha | hb
  · simp [ha.1,ha.2]
  · simp [hb.1,hb.2]

theorem SeparatedCutoffs.sub_index (h : SeparatedCutoffs f g)
    {n : ℕ} (hn : formIndex Ω p ≤ n) (T : Submodule ℂ (Sobolev (⊤ : Opens (Point d))))
    [FiniteDimensional ℂ T] (hT : IsStrictFormPositiveSubspace (wholeSpaceCutoffForm hg hL' p) T) :
    wholeSpaceCutoffIndex hf hL p ≤ ((n - Module.finrank ℂ T : ℕ) : ℕ∞) ∧
    Module.finrank ℂ T ≤ n :=
  strictFormIndex_sub_le (wholeSpaceCutoffForm_zero hf hL p) (wholeSpaceCutoffForm_zero hg hL' p)
    (s:=positiveForm (Ω:=Ω) p) (by simp [positiveForm,mass,energy])
    (wholeSpaceCutoffTrialLinear hf hL) (wholeSpaceCutoffTrialLinear hg hL')
    (h.add_form hf hL hg hL') hn T hT

end HighDimensionalNeumannPolya
