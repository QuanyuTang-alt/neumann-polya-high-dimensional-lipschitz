/-
Adapted for Lean 4.36 and arbitrary Euclidean dimension from Quanyu Tang and Zuoqin Wang,
planar-neumann-dirichlet-comparison-palomar, 097db4d249e46d6dfff0b1c552243265660282be,
Apache-2.0. See NOTICE for the original NeumannProduct development.
-/
module

public import HighDimensionalNeumannPolya.ComplexNeumannCount
public import NeumannProduct.LipschitzGeometry
import NeumannProduct.L2Dimension
import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import NeumannProduct.Rellich
import NeumannProduct.WeakConstancy
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NormNum

/-! # Compactness of the complex Sobolev embedding

The real and imaginary parts reduce the compactness proof to the real inward-shift
cover and mollification argument in the Neumann eigenvalue product development.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point HasLipschitzBoundary)
variable {d : ℕ}

private abbrev domainMeasure (Ω : Opens (Point d)) := volume.restrict (Ω : Set (Point d))

private def scalarPart (Ω : Opens (Point d)) (L : ℂ →L[ℝ] ℝ) : L2 Ω →L[ℝ] NeumannProduct.L2 Ω :=
  L.compLpL 2 (μ := domainMeasure Ω)

private theorem test_integral_scalarPart {Ω : Opens (Point d)} (L : ℂ →L[ℝ] ℝ)
    (φ : 𝓓(Ω, ℝ)) (u : L2 Ω) :
    (∫ x in (Ω : Set (Point d)), scalarPart Ω L u x * φ x) =
      L (∫ x in (Ω : Set (Point d)), φ x • u x) := by
  have hloc : LocallyIntegrable (u : Point d → ℂ) (domainMeasure Ω) :=
    (Lp.memLp u).locallyIntegrable (by norm_num)
  rw [← L.integral_comp_comm
    (hloc.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport)]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLp u] with x hx
  change L.compLp u x * φ x = L (φ x • u x)
  rw [hx, map_smul, smul_eq_mul, mul_comm]

private def gradientPart (Ω : Opens (Point d)) (L : ℂ →L[ℝ] ℝ) :
    GradientL2 Ω →L[ℝ] NeumannProduct.GradientL2 Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => NeumannProduct.L2 Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin d =>
      (scalarPart Ω L).comp (PiLp.proj 2 (fun _ : Fin d => L2 Ω) i))

private def ambientPart (Ω : Opens (Point d)) (L : ℂ →L[ℝ] ℝ) :
    Ambient Ω →L[ℝ] NeumannProduct.SobolevAmbient Ω :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (NeumannProduct.L2 Ω)
    (NeumannProduct.GradientL2 Ω)).symm.toContinuousLinearMap.comp
    (((scalarPart Ω L).comp (WithLp.fstL 2 ℝ (L2 Ω) (GradientL2 Ω))).prod
      ((gradientPart Ω L).comp (WithLp.sndL 2 ℝ (L2 Ω) (GradientL2 Ω))))

private theorem ambientPart_mem (Ω : Opens (Point d)) (L : ℂ →L[ℝ] ℝ) (u : Sobolev Ω) :
    ambientPart Ω L (u : Ambient Ω) ∈ NeumannProduct.H1Graph Ω := by
  intro i φ
  change (∫ x in (Ω : Set (Point d)), scalarPart Ω L u.val.fst x *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) =
    -(∫ x in (Ω : Set (Point d)), scalarPart Ω L (u.val.snd i) x * φ x)
  let ψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ
  have hψ (x : Point d) : ψ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    unfold ψ
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
    exact (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
  simp_rw [← hψ]
  rw [test_integral_scalarPart, test_integral_scalarPart]
  simp_rw [hψ]
  have hu : IsWeakGradient u.val.fst u.val.snd := u.property
  rw [hu i φ, map_neg]

private def sobolevPart (Ω : Opens (Point d)) (L : ℂ →L[ℝ] ℝ) : Sobolev Ω →L[ℝ] NeumannProduct.H1Graph Ω :=
  ((ambientPart Ω L).comp ((Sobolev Ω).subtypeL.restrictScalars ℝ)).codRestrict
    (NeumannProduct.H1Graph Ω) (ambientPart_mem Ω L)

private theorem value_sobolevPart (Ω : Opens (Point d)) (L : ℂ →L[ℝ] ℝ) (u : Sobolev Ω) :
    NeumannProduct.H1Graph.value Ω (sobolevPart Ω L u) = scalarPart Ω L (value Ω u) := rfl

/-- The embedding `H¹(Ω) → L²(Ω)` is compact for every bounded Lipschitz open set. -/
theorem isCompactOperator_value (Ω : Opens (Point d)) (hb : Bornology.IsBounded (Ω : Set (Point d)))
    (hLip : HasLipschitzBoundary (Ω : Set (Point d))) : IsCompactOperator (value Ω) := by
  have hreal := NeumannProduct.H1Graph.isCompactOperator_value (n := d) Ω hb hLip
  let realInclusion : NeumannProduct.L2 Ω →L[ℝ] L2 Ω :=
    Complex.ofRealCLM.compLpL 2 (μ := domainMeasure Ω)
  let imagInclusion : NeumannProduct.L2 Ω →L[ℝ] L2 Ω :=
    (Complex.I • Complex.ofRealCLM).compLpL 2 (μ := domainMeasure Ω)
  have h₁ := (hreal.comp_clm (sobolevPart Ω Complex.reCLM)).clm_comp realInclusion
  have h₂ := (hreal.comp_clm (sobolevPart Ω Complex.imCLM)).clm_comp imagInclusion
  have heq : (fun u : Sobolev Ω => realInclusion (NeumannProduct.H1Graph.value Ω
      (sobolevPart Ω Complex.reCLM u))) +
      (fun u : Sobolev Ω => imagInclusion (NeumannProduct.H1Graph.value Ω
      (sobolevPart Ω Complex.imCLM u))) = value Ω := by
    funext u
    simp only [Pi.add_apply, value_sobolevPart]
    let z := value Ω u
    let x := scalarPart Ω Complex.reCLM z
    let y := scalarPart Ω Complex.imCLM z
    change realInclusion x + imagInclusion y = z
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (realInclusion x) (imagInclusion y),
      Complex.ofRealCLM.coeFn_compLp x, (Complex.I • Complex.ofRealCLM).coeFn_compLp y,
      Complex.reCLM.coeFn_compLp z, Complex.imCLM.coeFn_compLp z] with p hp hRe hIm hx hy
    change realInclusion x p = (x p : ℂ) at hRe
    change imagInclusion y p = Complex.I * (y p : ℂ) at hIm
    change x p = Complex.re (z p) at hx
    change y p = Complex.im (z p) at hy
    rw [hp, Pi.add_apply, hRe, hIm, hx, hy, mul_comm Complex.I]
    exact Complex.re_add_im (z p)
  exact heq ▸ h₁.add h₂

/-- A complex weak Sobolev function with zero gradient is constant almost
everywhere on a connected open set. -/
theorem ae_eq_const_of_gradient_eq_zero {Ω : Opens (Point d)} (hconn : IsConnected (Ω : Set (Point d)))
    (u : Sobolev Ω) (hu : gradient Ω u = 0) :
    ∃ c : ℂ, ∀ᵐ x ∂volume.restrict (Ω : Set (Point d)), value Ω u x = c := by
  have hpart (L : ℂ →L[ℝ] ℝ) : NeumannProduct.IsWeakGradient (scalarPart Ω L (value Ω u)) 0 := by
    have h := (sobolevPart Ω L u).property
    change NeumannProduct.IsWeakGradient (scalarPart Ω L (value Ω u))
      (gradientPart Ω L (gradient Ω u)) at h
    rwa [hu, map_zero] at h
  obtain ⟨a, ha⟩ := NeumannProduct.ae_const_of_weakGradient_zero hconn _ (hpart Complex.reCLM)
  obtain ⟨b, hb⟩ := NeumannProduct.ae_const_of_weakGradient_zero hconn _ (hpart Complex.imCLM)
  refine ⟨(a : ℂ) + (b : ℂ) * Complex.I, ?_⟩
  filter_upwards [ha, hb, Complex.reCLM.coeFn_compLp (value Ω u),
    Complex.imCLM.coeFn_compLp (value Ω u)] with x hx hy hre him
  change (scalarPart Ω Complex.reCLM (value Ω u)) x = (value Ω u x).re at hre
  change (scalarPart Ω Complex.imCLM (value Ω u)) x = (value Ω u x).im at him
  rw [hre] at hx
  rw [him] at hy
  rw [← hx, ← hy]
  exact (Complex.re_add_im (value Ω u x)).symm

/-- Complex `L²` is infinite-dimensional on a nonempty open subset of positive dimension. -/
theorem not_moduleFinite_L2 (hd : 0 < d) {Ω : Opens (Point d)} (hΩ : (Ω : Set (Point d)).Nonempty) :
    ¬ Module.Finite ℂ (L2 Ω) := by
  intro h
  have : Module.Finite ℂ (L2 Ω) := h
  have : Module.Finite ℝ (L2 Ω) := Module.Finite.trans ℂ (L2 Ω)
  let J : NeumannProduct.L2 Ω →L[ℝ] L2 Ω := Complex.ofRealCLM.compLpL 2 (volume.restrict (Ω : Set (Point d)))
  have hJ : Function.Injective J := by
    intro u v huv
    apply Lp.ext
    have heq : J u =ᵐ[volume.restrict (Ω : Set (Point d))] J v := huv ▸ EventuallyEq.rfl
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL u, Complex.ofRealCLM.coeFn_compLpL v, heq]
      with x hu hv hx
    change J u x = (u x : ℂ) at hu
    change J v x = (v x : ℂ) at hv
    exact Complex.ofReal_injective (hu.symm.trans (hx.trans hv))
  exact NeumannProduct.not_moduleFinite_L2 (n := d) hd Ω hΩ
    (Module.Finite.of_injective J.toLinearMap hJ)

theorem resolvent_compact (Ω : Opens (Point d)) (hb : Bornology.IsBounded (Ω : Set (Point d)))
    (hLip : HasLipschitzBoundary (Ω : Set (Point d))) : IsCompactOperator (resolvent Ω) :=
  (isCompactOperator_value Ω hb hLip).comp_clm (valueAdjoint Ω)

end HighDimensionalNeumannPolya.ComplexNeumann
