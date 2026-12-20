module

public import HighDimensionalNeumannPolya.AnalyticDenominatorRoot
public import HighDimensionalNeumannPolya.CompactSmoothTranslation
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
Uniform principal roots of bounded continuous functions. A uniform
positive real-part bound gives continuity in the supremum norm, and
the square identity then gives the Fréchet derivative in that norm.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology Classical BoundedContinuousFunction

namespace HighDimensionalNeumannPolya

theorem principalRoot_re_lower {z : ℂ} {δ : ℝ} (_hδ : 0 < δ)
    (hz : δ ^ 2 ≤ z.re) : δ ≤ (Complex.sqrt z).re := by
  have he : (Complex.sqrt z).re = Real.sqrt ((‖z‖ + z.re) / 2) := by
    rw [Complex.sqrt, Complex.cpow_inv_two_re]
  rw [he]
  have harg : 0 ≤ (‖z‖ + z.re) / 2 := by
    nlinarith only [hz, sq_nonneg δ, norm_nonneg z]
  have hs := Real.sq_sqrt harg
  have hr := Real.sqrt_nonneg ((‖z‖ + z.re) / 2)
  nlinarith only [hs, hr, hz, Complex.re_le_norm z]

theorem principalRoot_sub_norm_le {z w : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hz : δ ^ 2 ≤ z.re) (hw : δ ^ 2 ≤ w.re) :
    ‖Complex.sqrt w - Complex.sqrt z‖ ≤ ‖w - z‖ / (2 * δ) := by
  have hsum : 2 * δ ≤ ‖Complex.sqrt w + Complex.sqrt z‖ := by
    have h := Complex.re_le_norm (Complex.sqrt w + Complex.sqrt z)
    rw [Complex.add_re] at h
    linarith only [h, principalRoot_re_lower hδ hz, principalRoot_re_lower hδ hw]
  have he : (Complex.sqrt w - Complex.sqrt z) * (Complex.sqrt w + Complex.sqrt z) =
      w - z := by
    have hzsq := principalRoot_square z
    have hwsq := principalRoot_square w
    calc
      _ = Complex.sqrt w ^ 2 - Complex.sqrt z ^ 2 := by ring
      _ = _ := by rw [hwsq, hzsq]
  have hn := congrArg norm he
  rw [norm_mul] at hn
  apply (le_div_iff₀ (by positivity : 0 < 2 * δ)).mpr
  exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans_eq hn

variable {α : Type*} [TopologicalSpace α]

def positivePrincipalRoot (f : α →ᵇ ℂ) (hf : ∀ x, 0 < (f x).re) : α →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.sqrt (f x))
    (by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact (Complex.differentiableAt_sqrt (Or.inl (hf x))).continuousAt.comp
        f.continuous.continuousAt)
    (Real.sqrt ‖f‖) (by
      intro x
      have hs := principalRoot_norm_sq (f x)
      have hr := Real.sq_sqrt (norm_nonneg f)
      nlinarith only [hs, hr, f.norm_coe_le_norm x,
        norm_nonneg (Complex.sqrt (f x)), Real.sqrt_nonneg ‖f‖])

def uniformPrincipalRoot (f : α →ᵇ ℂ) : α →ᵇ ℂ :=
  if hf : ∀ x, 0 < (f x).re then positivePrincipalRoot f hf else 0

theorem uniformPrincipalRoot_apply (f : α →ᵇ ℂ) (hf : ∀ x, 0 < (f x).re) (x : α) :
    uniformPrincipalRoot f x = Complex.sqrt (f x) := by
  simp only [uniformPrincipalRoot, dite_eq_left hf]
  rfl

theorem uniformPrincipalRoot_square (f : α →ᵇ ℂ) (hf : ∀ x, 0 < (f x).re) :
    uniformPrincipalRoot f * uniformPrincipalRoot f = f := by
  ext x
  change uniformPrincipalRoot f x * uniformPrincipalRoot f x = f x
  rw [uniformPrincipalRoot_apply f hf, ← pow_two, principalRoot_square]

theorem positiveReal_near_uniform (f g : α →ᵇ ℂ) {δ : ℝ}
    (_hδ : 0 < δ) (hf : ∀ x, δ ^ 2 ≤ (f x).re)
    (hg : ‖g - f‖ < δ ^ 2 / 2) :
    ∀ x, (δ / 2) ^ 2 ≤ (g x).re := by
  intro x
  have hn := (g - f).norm_coe_le_norm x
  have hr := Complex.re_le_norm (f x - g x)
  rw [norm_sub_rev] at hr
  change ‖g x - f x‖ ≤ ‖g - f‖ at hn
  rw [Complex.sub_re] at hr
  nlinarith only [hf x, hn, hr, hg, sq_nonneg δ]

theorem uniformPrincipalRoot_norm_sub_le (f g : α →ᵇ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ x, δ ^ 2 ≤ (f x).re)
    (hg : ∀ x, δ ^ 2 ≤ (g x).re) :
    ‖uniformPrincipalRoot g - uniformPrincipalRoot f‖ ≤ ‖g - f‖ / (2 * δ) := by
  have hfpos (x : α) : 0 < (f x).re := (sq_pos_of_pos hδ).trans_le (hf x)
  have hgpos (x : α) : 0 < (g x).re := (sq_pos_of_pos hδ).trans_le (hg x)
  apply BoundedContinuousFunction.norm_le (by positivity) |>.mpr
  intro x
  change ‖uniformPrincipalRoot g x - uniformPrincipalRoot f x‖ ≤ _
  rw [uniformPrincipalRoot_apply g hgpos, uniformPrincipalRoot_apply f hfpos]
  exact (principalRoot_sub_norm_le hδ (hf x) (hg x)).trans
    (div_le_div_of_nonneg_right ((g - f).norm_coe_le_norm x) (by positivity))

theorem continuousAt_uniformPrincipalRoot (f : α →ᵇ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ x, δ ^ 2 ≤ (f x).re) :
    ContinuousAt uniformPrincipalRoot f := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (δ ^ 2 / 2) (δ * ε), lt_min (by positivity) (mul_pos hδ hε), ?_⟩
  intro g hg
  rw [dist_eq_norm] at hg ⊢
  have hnear := positiveReal_near_uniform f g hδ hf (hg.trans_le (min_le_left _ _))
  have hfnear (x : α) : (δ / 2) ^ 2 ≤ (f x).re := by
    nlinarith only [hf x, sq_nonneg δ]
  have hn := uniformPrincipalRoot_norm_sub_le f g (by linarith : 0 < δ / 2) hfnear hnear
  have hsmall : ‖g - f‖ / (2 * (δ / 2)) < ε := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (δ / 2))).mpr
    nlinarith only [hg, min_le_right (δ ^ 2 / 2) (δ * ε)]
  exact hn.trans_lt hsmall

section Algebra

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]

theorem hasDerivAt_of_square (g h : ℂ → A) {g' : A} {z : ℂ}
    (hgc : ContinuousAt g z) (hh : HasDerivAt h g' z)
    (he : ∀ᶠ w in 𝓝 z, g w * g w = h w)
    (v : A) (hv : v * (g z + g z) = 1) :
    HasDerivAt g (v * g') z := by
  let L := ContinuousLinearMap.mul ℂ A (g z + g z)
  let M := ContinuousLinearMap.mul ℂ A v
  have hs : HasFDerivAt (fun a : A => a * a) L (g z) := by
    convert (hasFDerivAt_id (g z)).mul (hasFDerivAt_id (g z)) using 1
    · rfl
    · ext a
      change (g z + g z) * a = g z * a + g z * a
      ring
  have h := hs.of_comp_of_leftInverse hgc hh.hasFDerivAt he (f'symm := M) (by
    intro a
    change v * ((g z + g z) * a) = a
    rw [← mul_assoc, hv, one_mul])
  convert h.hasDerivAt using 1
  change v * g' = v * ((1 : ℂ) • g')
  rw [one_smul]

end Algebra

theorem differentiableAt_uniformPrincipalRoot_comp
    (f : ℂ → α →ᵇ ℂ) {z : ℂ} {δ : ℝ}
    (hf : DifferentiableAt ℂ f z) (hδ : 0 < δ)
    (hreal : ∀ x, δ ^ 2 ≤ (f z x).re) :
    DifferentiableAt ℂ (fun w => uniformPrincipalRoot (f w)) z := by
  let a := uniformPrincipalRoot (f z)
  have hpos (x : α) : 0 < (f z x).re := (sq_pos_of_pos hδ).trans_le (hreal x)
  let v : α →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => (Complex.sqrt (f z x) + Complex.sqrt (f z x))⁻¹)
      (by
        have hc := (positivePrincipalRoot (f z) hpos).continuous
        exact (hc.add hc).inv₀ (by
          intro x
          have hr := principalRoot_re_lower hδ (hreal x)
          intro he
          change Complex.sqrt (f z x) + Complex.sqrt (f z x) = 0 at he
          have hre := congrArg Complex.re he
          simp only [Complex.add_re, Complex.zero_re] at hre
          linarith))
      ((2 * δ)⁻¹) (by
        intro x
        rw [norm_inv]
        apply inv_anti₀ (by positivity)
        have hr := principalRoot_re_lower hδ (hreal x)
        have hn := Complex.re_le_norm (Complex.sqrt (f z x) + Complex.sqrt (f z x))
        rw [Complex.add_re] at hn
        linarith)
  have hv : v * (a + a) = 1 := by
    ext x
    change (Complex.sqrt (f z x) + Complex.sqrt (f z x))⁻¹ *
      (a x + a x) = 1
    dsimp only [a]
    rw [uniformPrincipalRoot_apply (f z) hpos]
    apply inv_mul_cancel₀
    intro he
    have hre := congrArg Complex.re he
    simp only [Complex.add_re, Complex.zero_re] at hre
    have hr := principalRoot_re_lower hδ (hreal x)
    linarith
  apply (hasDerivAt_of_square (fun w => uniformPrincipalRoot (f w)) f
    ((continuousAt_uniformPrincipalRoot (f z) hδ hreal).comp hf.continuousAt)
    hf.hasDerivAt ?_ v hv).differentiableAt
  have hnear : ∀ᶠ w in 𝓝 z, ‖f w - f z‖ < δ ^ 2 / 2 :=
    by simpa only [Metric.mem_ball, dist_eq_norm] using
      hf.continuousAt.eventually
        (Metric.ball_mem_nhds (f z) (by positivity : 0 < δ ^ 2 / 2))
  filter_upwards [hnear] with w hw
  have hr := positiveReal_near_uniform (f z) (f w) hδ hreal hw
  exact uniformPrincipalRoot_square (f w) (fun x =>
    (sq_pos_of_pos (by linarith : 0 < δ / 2)).trans_le (hr x))

end HighDimensionalNeumannPolya
