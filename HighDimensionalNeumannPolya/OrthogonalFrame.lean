module

public import HighDimensionalNeumannPolya.SphereAverage
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.CStarAlgebra.Basic

/-!
Haar probability on the actual compact group of real orthogonal operators.
The frame acts on Euclidean space through the unitary/isometry equivalence;
no random-frame law is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Metric TopologicalSpace
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

abbrev OrthogonalFrame (d : ℕ) := unitary (Point d →L[ℝ] Point d)

variable {d : ℕ}

instance frameOperator_continuousStar (d : ℕ) :
    ContinuousStar (Point d →L[ℝ] Point d) :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

def frameIsometry (U : OrthogonalFrame d) : Point d ≃ₗᵢ[ℝ] Point d :=
  Unitary.linearIsometryEquiv U

theorem frameIsometry_apply (U : OrthogonalFrame d) (x : Point d) :
    frameIsometry U x = (U : Point d →L[ℝ] Point d) x := rfl

theorem frameIsometry_mul (U V : OrthogonalFrame d) (x : Point d) :
    frameIsometry (U * V) x = frameIsometry U (frameIsometry V x) := rfl

theorem continuous_frame_apply (x : Point d) :
    Continuous (fun U : OrthogonalFrame d => frameIsometry U x) :=
  continuous_subtype_val.clm_apply continuous_const

theorem orthogonalFrame_isCompact (d : ℕ) :
    IsCompact (unitary (Point d →L[ℝ] Point d) : Set (Point d →L[ℝ] Point d)) := by
  apply isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_unitary, isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩⟩
  intro U hU
  apply U.opNorm_le_bound zero_le_one
  intro x
  rw [U.norm_map_of_mem_unitary hU x, one_mul]

instance orthogonalFrame_compactSpace (d : ℕ) : CompactSpace (OrthogonalFrame d) :=
  isCompact_iff_compactSpace.mp (orthogonalFrame_isCompact d)

def frameCompacts (d : ℕ) : PositiveCompacts (OrthogonalFrame d) :=
  ⟨⟨univ, isCompact_univ⟩, by
    simpa only [Compacts.coe_mk, interior_univ] using
      (Set.univ_nonempty : (univ : Set (OrthogonalFrame d)).Nonempty)⟩

def frameAverage (d : ℕ) : Measure (OrthogonalFrame d) :=
  Measure.haarMeasure (frameCompacts d)

instance frameAverage_probability (d : ℕ) : IsProbabilityMeasure (frameAverage d) := by
  refine ⟨?_⟩
  exact Measure.haarMeasure_self (K₀ := frameCompacts d)

instance frameAverage_isHaarMeasure (d : ℕ) : IsHaarMeasure (frameAverage d) := by
  unfold frameAverage
  infer_instance

instance frameAverage_regular (d : ℕ) : (frameAverage d).Regular := by
  unfold frameAverage
  infer_instance

instance frameAverage_isMulLeftInvariant (d : ℕ) :
    IsMulLeftInvariant (frameAverage d) := by
  unfold frameAverage
  infer_instance

instance frameAverage_isMulRightInvariant (d : ℕ) :
    IsMulRightInvariant (frameAverage d) := by
  constructor
  intro V
  apply ((Measure.haarMeasure_eq_iff (frameCompacts d)
    ((frameAverage d).map (fun U => U * V))).mpr ?_).symm
  change (frameAverage d).map (fun U => U * V) univ = 1
  exact measure_univ

theorem integral_frame_left (f : OrthogonalFrame d → ℝ) (V : OrthogonalFrame d) :
    (∫ U, f (V * U) ∂frameAverage d) = ∫ U, f U ∂frameAverage d :=
  integral_mul_left_eq_self f V

theorem integral_frame_right (f : OrthogonalFrame d → ℝ) (V : OrthogonalFrame d) :
    (∫ U, f (U * V) ∂frameAverage d) = ∫ U, f U ∂frameAverage d :=
  integral_mul_right_eq_self f V

def frameSphere (U : OrthogonalFrame d) (θ : UnitSphere d) : UnitSphere d :=
  sphereRotation (frameIsometry U) θ

theorem frameSphere_apply (U : OrthogonalFrame d) (θ : UnitSphere d) :
    (frameSphere U θ : Point d) = frameIsometry U θ := rfl

theorem continuous_frameSphere (θ : UnitSphere d) :
    Continuous (fun U : OrthogonalFrame d => frameSphere U θ) :=
  (continuous_frame_apply (θ : Point d)).subtype_mk _

theorem continuous_frameSphere_joint :
    Continuous (fun z : OrthogonalFrame d × UnitSphere d => frameSphere z.1 z.2) := by
  apply Continuous.subtype_mk
  exact continuous_fst.subtype_val.clm_apply continuous_snd.subtype_val

end HighDimensionalNeumannPolya
