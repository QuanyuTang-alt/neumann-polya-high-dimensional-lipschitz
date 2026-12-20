module

public import NeumannProduct.WeakNeumann
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
The complex weak Sobolev graph on an arbitrary Euclidean open set.
The tests are real smooth compactly supported functions; the distributional
identities themselves are complex-valued. No boundary condition or regularity
assumption is imposed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators Distributions InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

abbrev L2 (Ω : Opens (Point d)) :=
  Lp ℂ 2 (volume.restrict (Ω : Set (Point d)))

abbrev GradientL2 (Ω : Opens (Point d)) :=
  PiLp 2 (fun _ : Fin d => L2 Ω)

abbrev Ambient (Ω : Opens (Point d)) :=
  WithLp 2 (L2 Ω × GradientL2 Ω)

theorem testMemLp {Ω : Opens (Point d)} (φ : 𝓓(Ω, ℝ)) :
    MemLp (fun x => (φ x : ℂ)) 2 (volume.restrict (Ω : Set (Point d))) :=
  (NeumannProduct.testMemLp φ).ofReal

def testLp {Ω : Opens (Point d)} (φ : 𝓓(Ω, ℝ)) : L2 Ω :=
  (testMemLp φ).toLp _

private def testPartial {Ω : Opens (Point d)} (i : Fin d)
    (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ

private theorem testPartial_apply {Ω : Opens (Point d)} (i : Fin d)
    (φ : 𝓓(Ω, ℝ)) (x : Point d) :
    testPartial i φ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  rw [testPartial, TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv

theorem inner_testLp {Ω : Opens (Point d)} (φ : 𝓓(Ω, ℝ)) (u : L2 Ω) :
    ⟪testLp φ, u⟫_ℂ = ∫ x in (Ω : Set (Point d)), φ x • u x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(testMemLp φ).coeFn_toLp] with x hx
  simp only [testLp, hx, RCLike.inner_apply, Complex.conj_ofReal,
    Complex.real_smul, mul_comm]

/-- The complex-valued distributional gradient, tested against all real tests. -/
def IsWeakGradient {Ω : Opens (Point d)} (u : L2 Ω) (g : GradientL2 Ω) : Prop :=
  ∀ (i : Fin d) (φ : 𝓓(Ω, ℝ)),
    (∫ x in (Ω : Set (Point d)),
      (fderiv ℝ φ x (EuclideanSpace.single i 1)) • u x) =
    -(∫ x in (Ω : Set (Point d)), φ x • g i x)

private theorem isWeakGradient_iff_inner {Ω : Opens (Point d)}
    {u : L2 Ω} {g : GradientL2 Ω} :
    IsWeakGradient u g ↔ ∀ (i : Fin d) (φ : 𝓓(Ω, ℝ)),
      ⟪testLp (testPartial i φ), u⟫_ℂ = -⟪testLp φ, g i⟫_ℂ := by
  simp only [IsWeakGradient, inner_testLp, testPartial_apply]

private theorem eq_of_inner_testLp {Ω : Opens (Point d)} {u v : L2 Ω}
    (h : ∀ φ : 𝓓(Ω, ℝ), ⟪testLp φ, u⟫_ℂ = ⟪testLp φ, v⟫_ℂ) :
    u = v := by
  have hloc (w : L2 Ω) :
      LocallyIntegrableOn (w : Point d → ℂ) (Ω : Set (Point d)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp w).locallyIntegrable (by norm_num))
  have hd : Distribution.ofFun Ω (u : Point d → ℂ) volume ⊤ =
      Distribution.ofFun Ω (v : Point d → ℂ) volume ⊤ := by
    ext φ
    rw [Distribution.ofFun_apply (hloc u), Distribution.ofFun_apply (hloc v)]
    have hr (w : L2 Ω) : (∫ x, φ x • w x) =
        ∫ x in (Ω : Set (Point d)), φ x • w x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx => by simp [φ.zero_on_compl hx]).symm
    rw [hr u, hr v, ← inner_testLp, ← inner_testLp]
    exact h φ
  exact Lp.ext (Distribution.ofFun_injective (hloc u) (hloc v) hd)

theorem IsWeakGradient.unique {Ω : Opens (Point d)}
    {u : L2 Ω} {g h : GradientL2 Ω}
    (hg : IsWeakGradient u g) (hh : IsWeakGradient u h) : g = h := by
  ext i
  have heq : g i = h i := eq_of_inner_testLp fun φ =>
    neg_injective (((isWeakGradient_iff_inner.mp hg) i φ).symm.trans
      ((isWeakGradient_iff_inner.mp hh) i φ))
  rw [heq]

/-- The actual complex Sobolev graph. -/
def Sobolev (Ω : Opens (Point d)) : Submodule ℂ (Ambient Ω) where
  carrier := {p | IsWeakGradient p.fst p.snd}
  zero_mem' := by
    change IsWeakGradient (0 : L2 Ω) (0 : GradientL2 Ω)
    rw [isWeakGradient_iff_inner]
    intro i φ
    simp
  add_mem' := by
    intro x y hx hy
    change IsWeakGradient x.fst x.snd at hx
    change IsWeakGradient y.fst y.snd at hy
    change IsWeakGradient (x + y).fst (x + y).snd
    rw [isWeakGradient_iff_inner] at hx hy ⊢
    intro i φ
    change ⟪testLp (testPartial i φ), x.fst + y.fst⟫_ℂ =
      -⟪testLp φ, x.snd i + y.snd i⟫_ℂ
    rw [inner_add_right, inner_add_right, hx i φ, hy i φ, neg_add]
  smul_mem' := by
    intro c x hx
    change IsWeakGradient x.fst x.snd at hx
    change IsWeakGradient (c • x).fst (c • x).snd
    rw [isWeakGradient_iff_inner] at hx ⊢
    intro i φ
    change ⟪testLp (testPartial i φ), c • x.fst⟫_ℂ =
      -⟪testLp φ, c • x.snd i⟫_ℂ
    simp only [inner_smul_right, hx i φ, mul_neg]

theorem isClosed_sobolev (Ω : Opens (Point d)) :
    IsClosed (Sobolev Ω : Set (Ambient Ω)) := by
  change IsClosed {p : Ambient Ω | IsWeakGradient p.fst p.snd}
  simp only [isWeakGradient_iff_inner, Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun φ => ?_
  have hc : Continuous (fun p : Ambient Ω => p.snd i) :=
    ((PiLp.proj 2 _ i : GradientL2 Ω →L[ℂ] L2 Ω).continuous).comp
      (WithLp.continuous_snd 2 (L2 Ω) (GradientL2 Ω))
  exact isClosed_eq
    (continuous_const.inner (WithLp.continuous_fst 2 (L2 Ω) (GradientL2 Ω)))
    (continuous_const.inner hc).neg

instance (Ω : Opens (Point d)) : CompleteSpace (Sobolev Ω) :=
  (isClosed_sobolev Ω).isComplete.completeSpace_coe

def value (Ω : Opens (Point d)) : Sobolev Ω →L[ℂ] L2 Ω :=
  (WithLp.fstL 2 ℂ (L2 Ω) (GradientL2 Ω)).domRestrict (Sobolev Ω)

def gradient (Ω : Opens (Point d)) : Sobolev Ω →L[ℂ] GradientL2 Ω :=
  (WithLp.sndL 2 ℂ (L2 Ω) (GradientL2 Ω)).domRestrict (Sobolev Ω)

theorem value_injective (Ω : Opens (Point d)) : Function.Injective (value Ω) := by
  intro u v huv
  change u.val.fst = v.val.fst at huv
  have hu : IsWeakGradient u.val.fst u.val.snd := u.property
  have hv : IsWeakGradient v.val.fst v.val.snd := v.property
  have hh := hu.unique (huv.symm ▸ hv)
  apply Subtype.ext
  exact WithLp.ofLp_injective 2 (Prod.ext huv hh)

/-- Complex linear combinations of real tests are dense in complex `L²`. -/
theorem dense_testSpan (Ω : Opens (Point d)) :
    Dense (Submodule.span ℂ (Set.range (testLp (Ω := Ω))) : Set (L2 Ω)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro u hu
  apply eq_of_inner_testLp
  intro φ
  rw [inner_zero_right]
  exact (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨φ, rfl⟩)

private theorem exists_test_value {Ω : Opens (Point d)} (φ : 𝓓(Ω, ℝ)) :
    ∃ u : Sobolev Ω, value Ω u = testLp φ := by
  let g : GradientL2 Ω := WithLp.toLp 2 (fun i => testLp (testPartial i φ))
  have hg : IsWeakGradient (testLp φ) g := by
    intro i ψ
    have ha : (∫ x in (Ω : Set (Point d)),
        (fderiv ℝ ψ x (EuclideanSpace.single i 1)) • testLp φ x) =
        ∫ x in (Ω : Set (Point d)),
          (fderiv ℝ ψ x (EuclideanSpace.single i 1)) • (φ x : ℂ) := by
      apply integral_congr_ae
      filter_upwards [(testMemLp φ).coeFn_toLp] with x hx
      change testLp φ x = (φ x : ℂ) at hx
      rw [hx]
    have hb : (∫ x in (Ω : Set (Point d)), ψ x • g i x) =
        ∫ x in (Ω : Set (Point d)),
          ψ x • (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [(testMemLp (testPartial i φ)).coeFn_toLp] with x hx
      change ψ x • testLp (testPartial i φ) x = _
      change testLp (testPartial i φ) x = (testPartial i φ x : ℂ) at hx
      rw [hx, testPartial_apply]
    obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      φ.hasCompactSupport φ.contDiff (by simp)
    have hip := NeumannProduct.integration_by_parts_lipschitz hK ψ i
    simp_rw [(φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
      at hip
    rw [ha, hb]
    simp only [Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal,
      ← Complex.ofReal_neg]
    congr 1
    simpa only [mul_comm] using hip
  exact ⟨⟨WithLp.toLp 2 (testLp φ, g), hg⟩, rfl⟩

theorem denseRange_value (Ω : Opens (Point d)) : DenseRange (value Ω) := by
  change Dense ((value Ω).range : Set (L2 Ω))
  apply (dense_testSpan Ω).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨φ, rfl⟩
  exact exists_test_value φ

def mass {Ω : Opens (Point d)} (u v : Sobolev Ω) : ℂ :=
  ⟪value Ω u, value Ω v⟫_ℂ

def energy {Ω : Opens (Point d)} (u v : Sobolev Ω) : ℂ :=
  ⟪gradient Ω u, gradient Ω v⟫_ℂ

theorem sobolev_inner (Ω : Opens (Point d)) (u v : Sobolev Ω) :
    ⟪u, v⟫_ℂ = mass u v + energy u v :=
  WithLp.prod_inner_apply u.val v.val

end HighDimensionalNeumannPolya.ComplexNeumann
