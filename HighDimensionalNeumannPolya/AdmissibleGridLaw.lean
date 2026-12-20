module

public import HighDimensionalNeumannPolya.GridInverseSymbol

/-! The primary product law as a single law on admissible frozen
parameters, usable for every threshold, frame and time. -/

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

def admissibleParameters (ε : ℝ≥0) (p : PrimarySpace d) : Prop :=
  p.1 ∈ Icc (0:ℝ) 2 ∧ ∀ i : Fin d, |p.2 i| ≤ (ε:ℝ)*decayWeight i.val

theorem PrimaryBox.admissible {p : PrimarySpace d} (h : PrimaryBox ε p) :
    admissibleParameters ε p :=
  ⟨⟨zero_le_one.trans h.1.1,h.1.2⟩,h.2⟩

theorem admissibleParameters_measurable (d : ℕ) (ε : ℝ≥0) :
    MeasurableSet {p : PrimarySpace d | admissibleParameters ε p} := by
  unfold admissibleParameters
  rw [ofPred_and,ofPred_forall]
  exact (measurable_fst measurableSet_Icc).inter (MeasurableSet.iInter fun i =>
    measurableSet_le (by fun_prop) measurable_const)

open Classical in
def toFrozenParameter (ε : ℝ≥0) (p : PrimarySpace d) : OrdinaryFrozenParameters d ε :=
  if h : admissibleParameters ε p then (⟨p.2,h.2⟩,⟨p.1,h.1⟩)
  else (⟨0,fun i => by
    rw [PiLp.zero_apply,abs_zero]
    exact mul_nonneg ε.coe_nonneg (decayWeight_pos i.val).le⟩,
    ⟨0,le_rfl,by norm_num⟩)

theorem toFrozenParameter_eq {p : PrimarySpace d} (h : admissibleParameters ε p) :
    (toFrozenParameter ε p).coords = p := by
  rw [toFrozenParameter,dite_eq_left h]
  rfl

theorem toFrozenParameter_measurable (d : ℕ) (ε : ℝ≥0) :
    Measurable (toFrozenParameter (d:=d) ε) := by
  classical
  have hm := admissibleParameters_measurable d ε
  apply Measurable.prodMk
  · apply Measurable.subtype_mk
    change Measurable (fun p : PrimarySpace d => (toFrozenParameter ε p).1.val)
    have he : (fun p : PrimarySpace d => (toFrozenParameter ε p).1.val) =
        fun p => if admissibleParameters ε p then p.2 else 0 := by
      funext p
      unfold toFrozenParameter
      split <;> rfl
    rw [he]
    exact Measurable.ite hm measurable_snd measurable_const
  apply Measurable.subtype_mk
  change Measurable (fun p : PrimarySpace d => (toFrozenParameter ε p).2.val)
  have he : (fun p : PrimarySpace d => (toFrozenParameter ε p).2.val) =
      fun p => if admissibleParameters ε p then p.1 else 0 := by
    funext p
    unfold toFrozenParameter
    split <;> rfl
  rw [he]
  exact Measurable.ite hm measurable_fst measurable_const

def admissibleLaw (d : ℕ) (ε : ℝ≥0) := (parametersLaw d ε).map (toFrozenParameter ε)

theorem admissibleLaw_probability (d : ℕ) (hε : 0 < (ε:ℝ)) :
    IsProbabilityMeasure (admissibleLaw d ε) := by
  let := parametersLaw_probability d hε
  exact (Measure.isProbabilityMeasure_map_iff (toFrozenParameter_measurable _ _).aemeasurable).mpr inferInstance

theorem coords_measurable (d : ℕ) (ε : ℝ≥0) :
    Measurable (OrdinaryFrozenParameters.coords (d:=d) (ε:=ε)) := by
  unfold OrdinaryFrozenParameters.coords
  fun_prop

theorem coords_preserving (d : ℕ) (hε : 0 < (ε:ℝ)) :
    MeasurePreserving OrdinaryFrozenParameters.coords (admissibleLaw d ε) (parametersLaw d ε) := by
  refine ⟨coords_measurable _ _,?_⟩
  rw [admissibleLaw,Measure.map_map (coords_measurable _ _) (toFrozenParameter_measurable _ _)]
  refine (Measure.map_congr (g:=id) ?_).trans Measure.map_id
  filter_upwards [parametersLaw_box d hε] with p hp
  exact toFrozenParameter_eq hp.admissible

end HighDimensionalNeumannPolya
