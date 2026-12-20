module

public import HighDimensionalNeumannPolya.OrthogonalCount
public import HighDimensionalNeumannPolya.WholeSpaceCutoffFormIntegral
public import HighDimensionalNeumannPolya.GridSourceRotation

/-! Pull back both the full-space test and its cutoff restriction
through the same orthogonal transformation. -/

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

namespace ComplexNeumann
variable (S : Similarity d) (hs : S.scale = 1) (e : S.imageDomain Ω = Ω')

include hs e in
def rigidPull : Sobolev Ω' →ₗ[ℂ] Sobolev Ω := by
  subst Ω'
  exact pullRigidH1 S Ω hs

theorem rigidPull_value (u : Sobolev Ω') :
    value Ω (rigidPull S hs e u) =ᵐ[volume.restrict (Ω : Set (Point d))]
      fun x => value Ω' u (S.homeomorph x) := by
  subst Ω'
  exact similarityL2Linear_ae S Ω (value _ u)

theorem rigidPull_form (u : Sobolev Ω') :
    positiveForm p (rigidPull S hs e u) = positiveForm p u := by
  subst Ω'
  exact congrArg₂ (fun x y : ℂ => p * x.re - y.re)
    (pullRigid_mass S Ω hs u u) (pullRigid_energy S Ω hs u u)

theorem rigid_image_top : S.imageDomain (⊤ : Opens (Point d)) = ⊤ := by
  ext x
  exact ⟨fun _ => trivial,fun _ =>
    ⟨S.homeomorph.symm x,trivial,S.homeomorph.apply_symm_apply x⟩⟩

theorem rigid_cutoff (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hg : SpatialCutoffAdmissible Ω' L' α' g) (hL' : 0 ≤ L')
    (he : ∀ x, g (S.homeomorph x) = f x) (u : Sobolev (⊤ : Opens (Point d))) :
    rigidPull S hs e (wholeSpaceCutoffTrialLinear hg hL' u) =
      wholeSpaceCutoffTrialLinear hf hL (rigidPull S hs (rigid_image_top S) u) := by
  apply value_injective Ω
  apply Lp.ext
  have ha : ∀ᵐ x ∂volume.restrict (Ω : Set (Point d)),
      value Ω' (wholeSpaceCutoffTrialLinear hg hL' u) (S.homeomorph x) =
      (g (S.homeomorph x):ℂ) * value ⊤ u (S.homeomorph x) := by
    subst Ω'
    exact ae_similarity_pullback S Ω (wholeSpaceCutoffTrialLinear_value_coeFn hg hL' u)
  have hb := rigidPull_value S hs (rigid_image_top S) u
  have hm : volume.restrict (Ω : Set (Point d)) ≤ volume.restrict ((⊤ : Opens (Point d)) : Set (Point d)) :=
    Measure.restrict_mono (subset_univ _) le_rfl
  filter_upwards [rigidPull_value S hs e (wholeSpaceCutoffTrialLinear hg hL' u),ha,
    wholeSpaceCutoffTrialLinear_value_coeFn hf hL (rigidPull S hs (rigid_image_top S) u),
    ae_mono hm hb] with x hx hy hz hw
  exact hx.trans (hy.trans (by rw [he,← hw]; exact hz.symm))

include hs e in
theorem rigid_cutoff_index (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hg : SpatialCutoffAdmissible Ω' L' α' g) (hL' : 0 ≤ L')
    (he : ∀ x, g (S.homeomorph x) = f x) (p : ℝ) :
    wholeSpaceCutoffIndex hg hL' p ≤ wholeSpaceCutoffIndex hf hL p := by
  apply strictFormIndex_le_of_pullback _ _ (rigidPull S hs (rigid_image_top S))
    (wholeSpaceCutoffForm_zero _ _ _)
  intro u hu
  rw [wholeSpaceCutoffForm,← rigid_cutoff S hs e hf hL hg hL' he,rigidPull_form]
  exact hu

end ComplexNeumann

namespace GridSource
variable (C : GridSource d)

def index := wholeSpaceCutoffIndex C.cut C.nonneg ((d:ℝ)/2)

theorem rotate_index_le (U : OrthogonalFrame d) : (C.rotate U).index ≤ C.index := by
  let A := (frameIsometry U).symm
  let S : Similarity d := ⟨A.symm,1,zero_lt_one,0⟩
  have he : S.imageDomain C.Ω = (C.rotate U).Ω := by
    ext x
    change (∃ y ∈ (C.Ω : Set (Point d)), S.homeomorph y = x) ↔ A x ∈ (C.Ω : Set (Point d))
    simp only [S,Similarity.homeomorph_apply,one_smul,add_zero,A.symm_apply_eq]
    simp
  refine rigid_cutoff_index S rfl he C.cut C.nonneg (C.rotate U).cut (C.rotate U).nonneg ?_ _
  intro x
  change C.f (A (S.homeomorph x)) = _
  simp [S,Similarity.homeomorph_apply]

end GridSource
end HighDimensionalNeumannPolya
