module

public import HighDimensionalNeumannPolya.GridSourceBounds
public import HighDimensionalNeumannPolya.OrthogonalDomainGeometry

/-! Rotation of an admissible spatial cutoff and its scalar and vector
coefficients. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

theorem gradient_precompose_isometry {f : Point d → ℝ} (hf : Differentiable ℝ f)
    (A : Point d ≃ₗᵢ[ℝ] Point d) (x : Point d) :
    gradient (f ∘ A) x = A.symm (gradient f (A x)) := by
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left,← A.inner_map_map (A.symm _) y,A.apply_symm_apply,inner_gradient_left,
    fderiv_comp x (hf _) (A.differentiable _)]
  change fderiv ℝ f (A x) (fderiv ℝ A.toContinuousLinearEquiv x y) = _
  rw [A.toContinuousLinearEquiv.fderiv]
  rfl

namespace GridSource
variable (C : GridSource d) (U : OrthogonalFrame d)

def rotate : GridSource d where
  Ω := orthogonalDomain (frameIsometry U).symm C.Ω
  fin := (orthogonalDomain_volume _ _).trans_lt C.fin
  L := C.L
  nonneg := C.nonneg
  f := C.f ∘ (frameIsometry U).symm
  cut := by
    let A := (frameIsometry U).symm
    have he : spatialCutoffDefect (orthogonalDomain A C.Ω) (C.f ∘ A) =
        A ⁻¹' spatialCutoffDefect C.Ω C.f := rfl
    refine ⟨C.cut.smooth.comp A.contDiff, fun _ => C.cut.nonneg _,fun _ => C.cut.le_one _,?_,?_⟩
    · intro x
      rw [gradient_precompose_isometry (C.cut.smooth.differentiable (by norm_num)),
        LinearIsometryEquiv.norm_map]
      exact C.cut.gradient_le _
    · rw [he,A.measurePreserving.measure_preimage_emb A.toHomeomorph.measurableEmbedding,
        orthogonalDomain_domainVolume,normalizedHeatLoss_orthogonalDomain A C.Ω C.fin]
      exact C.cut.defect_le

theorem rotate_S : (C.rotate U).S = C.S := by
  rw [S,S]
  have h := (C.rotate U).fin
  unfold surfaceVolume
  change domainVolume (orthogonalDomain (frameIsometry U).symm C.Ω : Set (Point d)) -
    heatPairing _ (domainIndicator (orthogonalDomain (frameIsometry U).symm C.Ω) h) = _
  rw [orthogonalDomain_domainVolume,orthogonalDomain_domainIndicator (frameIsometry U).symm C.Ω C.fin h,
    heatPairing_orthogonalPullback]

theorem rotate_p : (C.rotate U).p = C.p ∘ (frameIsometry U).symm := by
  funext x
  by_cases h : (frameIsometry U).symm x ∈ (C.Ω : Set (Point d)) <;>
    simp [p,spatialCutoffPositionSymbol,rotate,orthogonalDomain,h]

theorem rotate_q : (C.rotate U).q = C.q ∘ (frameIsometry U).symm := by
  funext x
  by_cases h : (frameIsometry U).symm x ∈ (C.Ω : Set (Point d)) <;>
    simp [q,spatialCutoffQ0Symbol,spatialCutoffQ0,rotate,orthogonalDomain,h,
      gradient_precompose_isometry (C.cut.smooth.differentiable (by norm_num))]

theorem rotate_vector (x : Point d) :
    spatialCutoffQ1 (C.rotate U).Ω (C.rotate U).f x =
      frameIsometry U (spatialCutoffQ1 C.Ω C.f ((frameIsometry U).symm x)) := by
  by_cases h : (frameIsometry U).symm x ∈ (C.Ω : Set (Point d)) <;>
    simp [spatialCutoffQ1,rotate,orthogonalDomain,h,map_smul,
      gradient_precompose_isometry (C.cut.smooth.differentiable (by norm_num))]

end GridSource
end HighDimensionalNeumannPolya
