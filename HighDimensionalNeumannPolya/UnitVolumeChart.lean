module

public import HighDimensionalNeumannPolya.AffineDirectionalDensityCost
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Disintegration along an arbitrary prescribed unit direction. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

abbrev ParameterSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem unit_volume_chart {n : ℕ} (v : ParameterSpace (n+1)) (hv : ‖v‖ = 1) :
    ∃ e : (ParameterSpace n × ℝ) ≃L[ℝ] ParameterSpace (n+1), e (0,1) = v ∧
      MeasurePreserving e (volume.prod volume) volume := by
  let A := WithLp.prodContinuousLinearEquiv 2 ℝ (ParameterSpace n) ℝ
  let H := WithLp 2 (ParameterSpace n × ℝ)
  have hdim : Module.finrank ℝ H = n+1 := by
    rw [A.toLinearEquiv.finrank_eq, Module.finrank_prod, finrank_euclideanSpace,
      Fintype.card_fin, Module.finrank_self]
  have he : Nonempty (H ≃ₗᵢ[ℝ] ParameterSpace (Module.finrank ℝ H)) :=
    ⟨(stdOrthonormalBasis ℝ H).repr⟩
  rw [hdim] at he
  obtain ⟨B⟩ := he
  let u := B (A.symm (0,1))
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, B.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0 : ParameterSpace n)‖^2 + ‖(1:ℝ)‖^2 = _
    simp
  let R : ParameterSpace (n+1) ≃ₗᵢ[ℝ] ParameterSpace (n+1) := (ℝ ∙ (u-v))ᗮ.reflection
  have hR : R u = v := Submodule.reflection_sub (hu.trans hv.symm)
  refine ⟨A.symm.trans (B.trans R).toContinuousLinearEquiv, hR, ?_⟩
  exact (B.trans R).measurePreserving.comp (WithLp.volume_preserving_toLp (ParameterSpace n) ℝ)

end HighDimensionalNeumannPolya
