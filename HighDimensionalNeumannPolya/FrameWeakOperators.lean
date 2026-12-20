module

public import HighDimensionalNeumannPolya.AngularRange
public import HighDimensionalNeumannPolya.FrameTraceDistribution
public import HighDimensionalNeumannPolya.FrozenScalarSourceTrace

/-! Weak measurability of the square trial in the joint parameters.
Only the position projection varies with the actual rotation. -/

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

theorem WeaklyMeasurableOperators.comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {A : X → H →L[ℂ] H}
    (h : WeaklyMeasurableOperators A) {p : Y → X} (hp : Measurable p) :
    WeaklyMeasurableOperators (fun y => A (p y)) := fun f g => (h f g).comp hp

theorem weak_position_frame (Ω : Opens (Point d)) :
    WeaklyMeasurableOperators (fun U : OrthogonalFrame d =>
      positionProjection (orthogonalDomain (frameIsometry U).symm Ω)) := by
  have hc : Continuous (fun p : OrthogonalFrame d × Point d => (frameIsometry p.1).symm p.2) :=
    ((continuous_subtype_val.comp continuous_fst).star).clm_apply continuous_snd
  have hm : WeaklyMeasurableOperators (fun U : OrthogonalFrame d =>
      positionMultiplier (orthogonalDomain (frameIsometry U).symm Ω)) := by
    apply boundedSymbol_weaklyMeasurable_of_joint (fun U =>
      positionSymbol (orthogonalDomain (frameIsometry U).symm Ω))
    exact measurable_const.indicator (hc.measurable Ω.isOpen.measurableSet)
  exact (WeaklyMeasurableOperators.const (fourierCLM ℂ (FreeL2 d))).mul
    (hm.mul (WeaklyMeasurableOperators.const (fourierInvCLM ℂ (FreeL2 d))))

theorem weak_shell_frame (Ω : Opens (Point d)) (t : ℝ) :
    WeaklyMeasurableOperators (fun U : OrthogonalFrame d =>
      shellDoubleCommutator (orthogonalDomain (frameIsometry U).symm Ω) t) := by
  have h (i : Fin d) {A : OrthogonalFrame d → FreeL2 d →L[ℂ] FreeL2 d}
      (hA : WeaklyMeasurableOperators A) :
      WeaklyMeasurableOperators (fun U => multiplierCommutator (shellMomentumSymbol t i) (A U)) :=
    ((WeaklyMeasurableOperators.const _).mul hA).sub (hA.mul (WeaklyMeasurableOperators.const _))
  intro f g
  simp only [shellDoubleCommutator,sum_apply,inner_sum]
  exact Finset.measurable_sum _ (fun i _ => h i (h i (weak_position_frame Ω)) f g)

theorem weak_signed_frame (Ω : Opens (Point d)) (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (ht : 0 < t) :
    WeaklyMeasurableOperators (fun U : OrthogonalFrame d =>
      originalSignedNumerator (orthogonalDomain (frameIsometry U).symm Ω) ε ha ht) := by
  have w (i j : ℕ) := WeaklyMeasurableOperators.const (α:=OrthogonalFrame d)
    ((originalSignedProductSymbol (d:=d) ε ha ht i j).operator volume)
  have hp := weak_position_frame Ω
  have hu := w 0 0
  have hv := w 1 0
  exact ((((hv.mul hp).mul hu).add ((hu.mul hp).mul hv)).sub
    ((((hu.mul hp).mul (w 0 1)).mul hp).mul hu)).add
      ((hu.mul (weak_shell_frame Ω _)).mul hu)

theorem weak_frozen_inverse (d : ℕ) (ε : ℝ≥0) (ht : 0 < t) :
    WeaklyMeasurableOperators (fun p : OrdinaryFrozenParameters d ε =>
      (p.inverse ht).operator volume) := by
  apply boundedSymbol_weaklyMeasurable_of_joint (fun p : OrdinaryFrozenParameters d ε => p.inverse ht)
  have hm : Continuous (fun z : OrdinaryFrozenParameters d ε × Point d => physicalMomentum z.2) :=
    by unfold physicalMomentum; fun_prop
  have hd : Continuous (fun z : OrdinaryFrozenParameters d ε × Point d =>
      frozenDSymbol ε t z.1.1.val z.2) := by
    have hr := regularization_continuous (d:=d) ε
    unfold frozenDSymbol
    fun_prop
  have hv := (contDiff_physicalCentralCutoff ((d:ℝ)/2)).continuous.comp hm
  have hl : Continuous (fun z : OrdinaryFrozenParameters d ε × Point d => z.1.2.val) := by fun_prop
  exact Complex.continuous_ofReal.measurable.comp ((hd.pow 2).add (hl.mul hv)).sqrt.measurable.inv

end HighDimensionalNeumannPolya
