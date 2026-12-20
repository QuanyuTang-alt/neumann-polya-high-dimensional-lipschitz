/-
Adapted to arbitrary dimension from Quanyu Tang and Zuoqin Wang,
planar-neumann-dirichlet-comparison-palomar, 097db4d249e46d6dfff0b1c552243265660282be,
PlanarEigenvalueComparison/SimilarityValues.lean (Apache-2.0).
-/
module

public import NeumannProduct.Similarity
public import HighDimensionalNeumannPolya.ComplexSobolev

/-! Change of variables for L² functions and smooth compactly supported tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions InnerProductSpace ContDiff

namespace HighDimensionalNeumannPolya.ComplexNeumann
open NeumannProduct (Point)
variable {d : ℕ} (S : NeumannProduct.Similarity d) (Ω : Opens (Point d))

theorem integral_similarity_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (Point d) → E) :
    (∫ x in (Ω : Set (Point d)), f (S.homeomorph x)) =
      ((S.scale ^ d)⁻¹ : ℝ) • ∫ y in (S.imageDomain Ω : Set (Point d)), f y := by
  have h := S.homeomorph.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := volume.restrict (Ω : Set (Point d))) f
  change (∫ y, f y ∂Measure.map S.homeomorph (volume.restrict (Ω : Set (Point d)))) =
    (∫ x in (Ω : Set (Point d)), f (S.homeomorph x)) at h
  rw [← h, S.map_restrict_volume, integral_smul_measure, NeumannProduct.Similarity.density,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg S.scale_pos.le _))]

theorem ae_similarity_pullback {p : (Point d) → Prop}
    (h : ∀ᵐ y ∂volume.restrict (S.imageDomain Ω : Set (Point d)), p y) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Point d)), p (S.homeomorph x) := by
  apply S.homeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff.mp
  change ∀ᵐ x ∂Measure.map S.homeomorph (volume.restrict (Ω : Set (Point d))), p x
  rw [S.map_restrict_volume, ae_iff, smul_apply, ae_iff.mp h, smul_zero]

theorem memLp_similarity_pullback (u : L2 (S.imageDomain Ω)) :
    MemLp (fun x => u (S.homeomorph x)) 2 (volume.restrict (Ω : Set (Point d))) := by
  have h := (Lp.memLp u).smul_measure S.density_ne_top
  rw [← S.map_restrict_volume Ω] at h
  exact h.comp_of_map S.homeomorph.continuous.measurable.aemeasurable

def similarityL2Value (u : L2 (S.imageDomain Ω)) : L2 Ω := (memLp_similarity_pullback S Ω u).toLp _

theorem similarityL2Value_ae (u : L2 (S.imageDomain Ω)) :
    similarityL2Value S Ω u =ᵐ[volume.restrict (Ω : Set (Point d))] fun x => u (S.homeomorph x) :=
  (memLp_similarity_pullback S Ω u).coeFn_toLp

theorem inner_similarityL2Value (u v : L2 (S.imageDomain Ω)) :
    ⟪similarityL2Value S Ω u, similarityL2Value S Ω v⟫_ℂ = ((S.scale ^ d)⁻¹ : ℝ) • ⟪u, v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_similarity_pullback S Ω]
  apply integral_congr_ae
  filter_upwards [similarityL2Value_ae S Ω u, similarityL2Value_ae S Ω v] with x hx hy
  rw [hx, hy]

def similarityL2Linear : L2 (S.imageDomain Ω) →ₗ[ℂ] L2 Ω where
  toFun := similarityL2Value S Ω
  map_add' u v := by
    apply Lp.ext
    filter_upwards [similarityL2Value_ae S Ω (u + v), similarityL2Value_ae S Ω u, similarityL2Value_ae S Ω v,
      Lp.coeFn_add (similarityL2Value S Ω u) (similarityL2Value S Ω v),
      ae_similarity_pullback S Ω (Lp.coeFn_add u v)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, h₅, Pi.add_apply, Pi.add_apply, h₂, h₃]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [similarityL2Value_ae S Ω (c • u), similarityL2Value_ae S Ω u,
      Lp.coeFn_smul c (similarityL2Value S Ω u), ae_similarity_pullback S Ω (Lp.coeFn_smul c u)]
      with x h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply]
    rw [h₁, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₂]

/-- A transported test function on the image of the domain. -/
def similarityPushTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓓(Ω, E)) : 𝓓(S.imageDomain Ω, E) := by
  have hd : ContDiff ℝ (∞ : ℕ∞ω) (S.homeomorph.symm : (Point d) → (Point d)) := by
    rw [show (S.homeomorph.symm : (Point d) → (Point d)) =
      fun x => S.scale⁻¹ • S.orthogonal.symm (x - S.translation) from funext S.homeomorph_symm_apply]
    exact (S.orthogonal.symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_id.sub contDiff_const)).const_smul _
  refine ⟨(φ : (Point d) → E) ∘ S.homeomorph.symm, φ.contDiff.comp hd, φ.hasCompactSupport.comp_homeomorph S.homeomorph.symm,
    fun y hy => ⟨S.homeomorph.symm y, φ.tsupport_subset ?_, S.homeomorph.apply_symm_apply y⟩⟩
  exact tsupport_comp_subset_preimage (φ : (Point d) → E) S.homeomorph.symm.continuous hy

theorem coe_similarityPushTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓓(Ω, E)) : (similarityPushTest S Ω φ : (Point d) → E) = φ ∘ S.homeomorph.symm := by
  unfold similarityPushTest
  rfl

theorem similarityPushTest_homeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓓(Ω, E)) (x : (Point d)) : similarityPushTest S Ω φ (S.homeomorph x) = φ x :=
  congrArg φ (S.homeomorph.symm_apply_apply x)

theorem fderiv_similarityPushTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓓(Ω, E)) (x v : (Point d)) :
    fderiv ℝ (similarityPushTest S Ω φ) (S.homeomorph x) (S.orthogonal v) = S.scale⁻¹ • fderiv ℝ φ x v := by
  let y := S.homeomorph x
  let e := S.orthogonal.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he : HasFDerivAt (S.homeomorph.symm : (Point d) → (Point d)) (S.scale⁻¹ • e) y := by
    have h := (e.hasFDerivAt (x := y - S.translation)).comp y ((hasFDerivAt_id y).sub_const S.translation)
    convert h.const_smul S.scale⁻¹ using 1
    · exact funext S.homeomorph_symm_apply
    · ext w
      simp [e]
  have h := ((φ.contDiff.differentiable (by simp) (S.homeomorph.symm y)).hasFDerivAt).comp y he
  change HasFDerivAt (similarityPushTest S Ω φ : (Point d) → E) _ y at h
  rw [h.fderiv]
  simp only [y, ContinuousLinearMap.comp_apply, smul_apply, e, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply, map_smul,
    Homeomorph.symm_apply_apply]

theorem similarityL2Linear_ae (u : L2 (S.imageDomain Ω)) :
    similarityL2Linear S Ω u =ᵐ[volume.restrict (Ω : Set (Point d))]
      fun x => u (S.homeomorph x) :=
  similarityL2Value_ae S Ω u

theorem inner_similarityL2Linear (u v : L2 (S.imageDomain Ω)) :
    ⟪similarityL2Linear S Ω u, similarityL2Linear S Ω v⟫_ℂ =
      ((S.scale ^ d)⁻¹ : ℝ) • ⟪u, v⟫_ℂ :=
  inner_similarityL2Value S Ω u v

end HighDimensionalNeumannPolya.ComplexNeumann
