module

public import HighDimensionalNeumannPolya.LipschitzDilation
public import HighDimensionalNeumannPolya.SimilarityValues
public import HighDimensionalNeumannPolya.LipschitzSpectrum
public import HighDimensionalNeumannPolya.FormIndexComparison
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Weak derivatives under a positive dilation. Pullback from sΩ to Ω
multiplies mass by s⁻ᵈ and energy by s² s⁻ᵈ. Applying the same argument
with the inverse dilation transports the exact strict count. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Distributions InnerProductSpace ComplexConjugate
namespace HighDimensionalNeumannPolya.LipschitzDomain
open ComplexNeumann
open NeumannProduct (Point)
variable {d : ℕ} (Ω : LipschitzDomain d) {s : ℝ}

/-- Pullback from sΩ to Ω without mass normalization. -/
def pullL2 (hs : 0 < s) :
    ComplexNeumann.L2 (Ω.dilate hs).domain →ₗ[ℂ] ComplexNeumann.L2 Ω.domain :=
  similarityL2Linear (dilation d hs) Ω.domain

theorem pullL2_ae (hs : 0 < s) (u : ComplexNeumann.L2 (Ω.dilate hs).domain) :
    ∀ᵐ x ∂volume.restrict (Ω.domain : Set (Point d)),
      Ω.pullL2 hs u x = u ((dilation d hs).homeomorph x) :=
  similarityL2Linear_ae (dilation d hs) Ω.domain u

theorem pullL2_inner (hs : 0 < s) (u v : ComplexNeumann.L2 (Ω.dilate hs).domain) :
    ⟪Ω.pullL2 hs u, Ω.pullL2 hs v⟫_ℂ = ((s ^ d)⁻¹ : ℝ) • ⟪u, v⟫_ℂ :=
  inner_similarityL2Linear (dilation d hs) Ω.domain u v

theorem weakGradient_pullL2 (hs : 0 < s) (u : ComplexNeumann.Sobolev (Ω.dilate hs).domain) :
    ComplexNeumann.IsWeakGradient
      (Ω.pullL2 hs (value (Ω.dilate hs).domain u))
      (WithLp.toLp 2 (fun i => (s : ℂ) • Ω.pullL2 hs (gradient (Ω.dilate hs).domain u i))) := by
  intro i φ
  let S := dilation d hs
  let ψ := similarityPushTest S Ω.domain φ
  let e := EuclideanSpace.single i (1 : ℝ)
  let f := value (Ω.dilate hs).domain u
  let g := gradient (Ω.dilate hs).domain u i
  have h : (∫ y in (S.imageDomain Ω.domain : Set (Point d)), fderiv ℝ ψ y e • f y) =
      -(∫ y in (S.imageDomain Ω.domain : Set (Point d)), ψ y • g y) := u.property i ψ
  have h' := congrArg (fun z : ℂ => ((s ^ d)⁻¹ : ℝ) • z) h
  change ((S.scale ^ d)⁻¹ : ℝ) • _ = ((S.scale ^ d)⁻¹ : ℝ) • (-_) at h'
  rw [smul_neg, ← integral_similarity_pullback S Ω.domain,
    ← integral_similarity_pullback S Ω.domain] at h'
  have hleft : (∫ x in (Ω.domain : Set (Point d)), fderiv ℝ φ x e • Ω.pullL2 hs f x) =
      s • ∫ x in (Ω.domain : Set (Point d)), fderiv ℝ ψ (S.homeomorph x) e • f (S.homeomorph x) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Ω.pullL2_ae hs f] with x hx
    have hD : fderiv ℝ ψ (S.homeomorph x) e = s⁻¹ • fderiv ℝ φ x e :=
      fderiv_similarityPushTest S Ω.domain φ x e
    rw [hx, hD, smul_smul, smul_eq_mul s⁻¹, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hright : (∫ x in (Ω.domain : Set (Point d)), φ x • ((s : ℂ) • Ω.pullL2 hs g) x) =
      s • ∫ x in (Ω.domain : Set (Point d)), ψ (S.homeomorph x) • g (S.homeomorph x) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Ω.pullL2_ae hs g, Lp.coeFn_smul (s : ℂ) (Ω.pullL2 hs g)] with x hx hy
    rw [hy, Pi.smul_apply, hx, show ψ (S.homeomorph x) = φ x from
      similarityPushTest_homeomorph S Ω.domain φ x, smul_comm (φ x) (s : ℂ)]
    exact Complex.real_smul.symm
  change (∫ x in (Ω.domain : Set (Point d)), fderiv ℝ φ x e • Ω.pullL2 hs f x) =
    -(∫ x in (Ω.domain : Set (Point d)), φ x • ((s : ℂ) • Ω.pullL2 hs g) x)
  rw [hleft, hright, h', smul_neg]

def pullH1 (hs : 0 < s) :
    ComplexNeumann.Sobolev (Ω.dilate hs).domain →ₗ[ℂ] ComplexNeumann.Sobolev Ω.domain where
  toFun u := ⟨WithLp.toLp 2 (Ω.pullL2 hs (value _ u),
    WithLp.toLp 2 (fun i => (s : ℂ) • Ω.pullL2 hs (gradient _ u i))), Ω.weakGradient_pullL2 hs u⟩
  map_add' u v := by
    apply value_injective Ω.domain
    rw [map_add (value Ω.domain)]
    exact map_add ((Ω.pullL2 hs).comp (value (Ω.dilate hs).domain).toLinearMap) u v
  map_smul' c u := by
    apply value_injective Ω.domain
    rw [map_smul (value Ω.domain)]
    exact map_smul ((Ω.pullL2 hs).comp (value (Ω.dilate hs).domain).toLinearMap) c u

theorem pullH1_value (hs : 0 < s) (u : ComplexNeumann.Sobolev (Ω.dilate hs).domain) :
    value Ω.domain (Ω.pullH1 hs u) = Ω.pullL2 hs (value (Ω.dilate hs).domain u) := rfl

theorem pullH1_gradient (hs : 0 < s) (u : ComplexNeumann.Sobolev (Ω.dilate hs).domain)
    (i : Fin d) :
    gradient Ω.domain (Ω.pullH1 hs u) i =
      (s : ℂ) • Ω.pullL2 hs (gradient (Ω.dilate hs).domain u i) := rfl

theorem pullH1_mass (hs : 0 < s) (u v : ComplexNeumann.Sobolev (Ω.dilate hs).domain) :
    mass (Ω.pullH1 hs u) (Ω.pullH1 hs v) = ((s ^ d)⁻¹ : ℝ) • mass u v :=
  Ω.pullL2_inner hs _ _

theorem pullH1_energy (hs : 0 < s) (u v : ComplexNeumann.Sobolev (Ω.dilate hs).domain) :
    energy (Ω.pullH1 hs u) (Ω.pullH1 hs v) = (s^2 * (s ^ d)⁻¹ : ℝ) • energy u v := by
  simp only [energy, PiLp.inner_apply, Ω.pullH1_gradient, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Ω.pullL2_inner, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem pullH1_positiveForm (hs : 0 < s) (E : ℝ)
    (u : ComplexNeumann.Sobolev (Ω.dilate hs).domain) :
    positiveForm (s^2 * E) (Ω.pullH1 hs u) = s^2 * (s ^ d)⁻¹ * positiveForm E u := by
  simp only [positiveForm, Ω.pullH1_mass, Ω.pullH1_energy, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem formIndex_dilate_le (hs : 0 < s) (E : ℝ) :
    formIndex (Ω.dilate hs).domain E ≤ formIndex Ω.domain (s^2 * E) := by
  apply strictFormIndex_le_of_pullback (positiveForm E) (positiveForm (s^2 * E)) (Ω.pullH1 hs)
  · simp only [positiveForm, mass, energy, map_zero, inner_zero_left, Complex.zero_re, mul_zero, sub_zero]
  · intro u hu
    rw [Ω.pullH1_positiveForm]
    exact mul_pos (by positivity) hu

theorem formIndex_dilate (hs : 0 < s) (E : ℝ) :
    formIndex (Ω.dilate hs).domain E = formIndex Ω.domain (s^2 * E) := by
  refine le_antisymm (Ω.formIndex_dilate_le hs E) ?_
  have h := (Ω.dilate hs).formIndex_dilate_le (inv_pos.mpr hs) (s^2 * E)
  rw [Ω.dilate_inv hs, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hs.ne')] at h
  exact h

theorem N_dilate (hd : 0 < d) (hs : 0 < s) {E : ℝ} (hE : 0 < E) :
    (Ω.dilate hs).N E = Ω.N (s^2 * E) := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [(Ω.dilate hs).N_eq_formIndex hd hE, Ω.N_eq_formIndex hd (by positivity),
    Ω.formIndex_dilate]

end HighDimensionalNeumannPolya.LipschitzDomain
