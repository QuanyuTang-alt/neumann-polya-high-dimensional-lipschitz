module

public import HighDimensionalNeumannPolya.PolynomialTestApproximation
public import HighDimensionalNeumannPolya.SeparatedPolynomialProfiles
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
Joint C1 approximation of the actual affine factors in a retained
coefficient. The two polynomials are chosen on fixed scalar intervals
before any physical dimension, frame, domain or translation. Their
product is exactly the polynomial used by the finite separation theorem.
-/

@[expose] public noncomputable section

open Set
open scoped Polynomial ContDiff

namespace HighDimensionalNeumannPolya

def retainedScalarProjection (i : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

def retainedXLinear : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  retainedScalarProjection 0 + retainedScalarProjection 1 + retainedScalarProjection 3

def retainedDenominatorLinear : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  retainedScalarProjection 3 + retainedScalarProjection 1 +
    (2 : ℝ) • retainedScalarProjection 2 + retainedScalarProjection 4

theorem retainedXLinear_apply (z : Fin 5 → ℝ) :
    retainedXLinear z = z 0 + z 1 + z 3 := rfl

theorem retainedDenominatorLinear_apply (z : Fin 5 → ℝ) :
    retainedDenominatorLinear z = z 3 + z 1 + 2 * z 2 + z 4 := rfl

theorem norm_retainedXLinear_le : ‖retainedXLinear‖ ≤ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [retainedXLinear_apply]
  have h := (norm_add_le (z 0 + z 1) (z 3)).trans
    (add_le_add (norm_add_le (z 0) (z 1)) le_rfl)
  exact h.trans (by
    have h0 := norm_le_pi_norm z (0 : Fin 5)
    have h1 := norm_le_pi_norm z (1 : Fin 5)
    have h3 := norm_le_pi_norm z (3 : Fin 5)
    linarith only [h0, h1, h3])

theorem norm_retainedDenominatorLinear_le : ‖retainedDenominatorLinear‖ ≤ 5 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [retainedDenominatorLinear_apply]
  have h := (norm_add_le (z 3 + z 1 + 2 * z 2) (z 4)).trans
    (add_le_add ((norm_add_le (z 3 + z 1) (2 * z 2)).trans
      (add_le_add (norm_add_le (z 3) (z 1)) le_rfl)) le_rfl)
  rw [norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num] at h
  exact h.trans (by
    have h1 := norm_le_pi_norm z (1 : Fin 5)
    have h2 := norm_le_pi_norm z (2 : Fin 5)
    have h3 := norm_le_pi_norm z (3 : Fin 5)
    have h4 := norm_le_pi_norm z (4 : Fin 5)
    linarith only [h1, h2, h3, h4])

def retainedScalarProduct (f g : ℝ → ℝ) (z : Fin 5 → ℝ) : ℝ :=
  f (retainedXLinear z) * g (retainedDenominatorLinear z)

theorem retainedScalarProduct_hasFDerivAt {f g : ℝ → ℝ} (z : Fin 5 → ℝ)
    (hf : DifferentiableAt ℝ f (retainedXLinear z))
    (hg : DifferentiableAt ℝ g (retainedDenominatorLinear z)) :
    HasFDerivAt (retainedScalarProduct f g)
      ((f (retainedXLinear z) * deriv g (retainedDenominatorLinear z)) •
          retainedDenominatorLinear +
        (g (retainedDenominatorLinear z) * deriv f (retainedXLinear z)) •
          retainedXLinear) z := by
  have h := (hf.hasDerivAt.comp_hasFDerivAt z retainedXLinear.hasFDerivAt).mul
    (hg.hasDerivAt.comp_hasFDerivAt z retainedDenominatorLinear.hasFDerivAt)
  change HasFDerivAt (retainedScalarProduct f g) _ z at h
  convert h using 1
  simp only [Function.comp_apply, smul_smul]

theorem real_product_approximation_le {a b a' b' η K : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : |a| ≤ K) (hb : |b| ≤ K)
    (ha' : |a' - a| ≤ η) (hb' : |b' - b| ≤ η) :
    |a' * b' - a * b| ≤ η * (2 * K + 1) := by
  have hK : 0 ≤ K := (abs_nonneg a).trans ha
  have hb'K : |b'| ≤ K + 1 := by
    have h := (abs_add_le (b' - b) b).trans (add_le_add hb' hb)
    rw [sub_add_cancel] at h
    linarith only [h, hη1]
  rw [show a' * b' - a * b = (a' - a) * b' + a * (b' - b) by ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul ha' hb'K (abs_nonneg _) hη
    have h2 := mul_le_mul ha hb' (abs_nonneg _) hK
    nlinarith only [h1, h2])

theorem retainedScalarProduct_C1_error_le {f g : ℝ → ℝ}
    (q r : ℝ[X]) (z : Fin 5 → ℝ)
    (hf : DifferentiableAt ℝ f (retainedXLinear z))
    (hg : DifferentiableAt ℝ g (retainedDenominatorLinear z))
    {η K : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hfK : |f (retainedXLinear z)| ≤ K)
    (hgK : |g (retainedDenominatorLinear z)| ≤ K)
    (hf'K : |deriv f (retainedXLinear z)| ≤ K)
    (hg'K : |deriv g (retainedDenominatorLinear z)| ≤ K)
    (hq : |q.eval (retainedXLinear z) - f (retainedXLinear z)| ≤ η)
    (hr : |r.eval (retainedDenominatorLinear z) -
      g (retainedDenominatorLinear z)| ≤ η)
    (hq' : |q.derivative.eval (retainedXLinear z) - deriv f (retainedXLinear z)| ≤ η)
    (hr' : |r.derivative.eval (retainedDenominatorLinear z) -
      deriv g (retainedDenominatorLinear z)| ≤ η) :
    |retainedScalarProduct q.eval r.eval z - retainedScalarProduct f g z| ≤
        η * (2 * K + 1) ∧
      ‖fderiv ℝ (fun y => retainedScalarProduct q.eval r.eval y -
          retainedScalarProduct f g y) z‖ ≤ 8 * (η * (2 * K + 1)) := by
  have hv := real_product_approximation_le hη hη1 hfK hgK hq hr
  have hD := real_product_approximation_le hη hη1 hfK hg'K hq hr'
  have hX := real_product_approximation_le hη hη1 hgK hf'K hr hq'
  have hp := retainedScalarProduct_hasFDerivAt z q.differentiableAt r.differentiableAt
  have hs := retainedScalarProduct_hasFDerivAt z hf hg
  have he := hp.sub hs
  change HasFDerivAt (fun y => retainedScalarProduct q.eval r.eval y -
    retainedScalarProduct f g y) _ z at he
  refine ⟨hv, ?_⟩
  rw [he.fderiv]
  simp only [Polynomial.deriv]
  rw [show
    (q.eval (retainedXLinear z) * r.derivative.eval (retainedDenominatorLinear z)) •
        retainedDenominatorLinear +
      (r.eval (retainedDenominatorLinear z) * q.derivative.eval (retainedXLinear z)) •
        retainedXLinear -
      ((f (retainedXLinear z) * deriv g (retainedDenominatorLinear z)) •
          retainedDenominatorLinear +
        (g (retainedDenominatorLinear z) * deriv f (retainedXLinear z)) •
          retainedXLinear) =
    (q.eval (retainedXLinear z) * r.derivative.eval (retainedDenominatorLinear z) -
        f (retainedXLinear z) * deriv g (retainedDenominatorLinear z)) •
          retainedDenominatorLinear +
      (r.eval (retainedDenominatorLinear z) * q.derivative.eval (retainedXLinear z) -
        g (retainedDenominatorLinear z) * deriv f (retainedXLinear z)) •
          retainedXLinear by
      ext e
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      ring]
  have hK : 0 ≤ K := (abs_nonneg _).trans hfK
  have hC : 0 ≤ η * (2 * K + 1) := by positivity
  exact (norm_add_le _ _).trans (by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := mul_le_mul hD norm_retainedDenominatorLinear_le (norm_nonneg _) hC
    have h2 := mul_le_mul hX norm_retainedXLinear_le (norm_nonneg _) hC
    nlinarith only [h1, h2])

theorem exists_retainedScalarProduct_C1_approximation {f g : ℝ → ℝ}
    {a b c e ε : ℝ} (hab : a ≤ b) (hce : c ≤ e)
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ Icc c e, DifferentiableAt ℝ g x)
    (hf' : ContinuousOn (deriv f) (Icc a b))
    (hg' : ContinuousOn (deriv g) (Icc c e)) (hε : 0 < ε) :
    ∃ q r : ℝ[X], ∀ z : Fin 5 → ℝ,
      retainedXLinear z ∈ Icc a b → retainedDenominatorLinear z ∈ Icc c e →
        |retainedScalarProduct q.eval r.eval z - retainedScalarProduct f g z| ≤ ε ∧
          ‖fderiv ℝ (fun y => retainedScalarProduct q.eval r.eval y -
              retainedScalarProduct f g y) z‖ ≤ ε := by
  have hfc : ContinuousOn f (Icc a b) :=
    (show DifferentiableOn ℝ f (Icc a b) from
      fun x hx => (hf x hx).differentiableWithinAt).continuousOn
  have hgc : ContinuousOn g (Icc c e) :=
    (show DifferentiableOn ℝ g (Icc c e) from
      fun x hx => (hg x hx).differentiableWithinAt).continuousOn
  obtain ⟨K1, hK1⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hfc
  obtain ⟨K2, hK2⟩ := (isCompact_Icc : IsCompact (Icc c e)).exists_bound_of_continuousOn hgc
  obtain ⟨K3, hK3⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hf'
  obtain ⟨K4, hK4⟩ := (isCompact_Icc : IsCompact (Icc c e)).exists_bound_of_continuousOn hg'
  let K := 1 + |K1| + |K2| + |K3| + |K4|
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hKi : K1 ≤ K ∧ K2 ≤ K ∧ K3 ≤ K ∧ K4 ≤ K := by
    have h1 := le_abs_self K1
    have h2 := le_abs_self K2
    have h3 := le_abs_self K3
    have h4 := le_abs_self K4
    dsimp only [K]
    constructor
    · linarith only [h1, abs_nonneg K2, abs_nonneg K3, abs_nonneg K4]
    constructor
    · linarith only [h2, abs_nonneg K1, abs_nonneg K3, abs_nonneg K4]
    constructor
    · linarith only [h3, abs_nonneg K1, abs_nonneg K2, abs_nonneg K4]
    · linarith only [h4, abs_nonneg K1, abs_nonneg K2, abs_nonneg K3]
  let C := 8 * (2 * K + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  let η := min 1 (ε / C)
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε hC)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηC : η * C ≤ ε :=
    (le_div_iff₀ hC).mp (min_le_right _ _)
  obtain ⟨q, _, hq⟩ := exists_polynomial_C1_approximation_on hab hf hf' hη
  obtain ⟨r, _, hr⟩ := exists_polynomial_C1_approximation_on hce hg hg' hη
  refine ⟨q, r, ?_⟩
  intro z hzX hzD
  have h := retainedScalarProduct_C1_error_le q r z (hf _ hzX) (hg _ hzD) hη.le hη1
    (by simpa only [Real.norm_eq_abs] using (hK1 _ hzX).trans hKi.1)
    (by simpa only [Real.norm_eq_abs] using (hK2 _ hzD).trans hKi.2.1)
    (by simpa only [Real.norm_eq_abs] using (hK3 _ hzX).trans hKi.2.2.1)
    (by simpa only [Real.norm_eq_abs] using (hK4 _ hzD).trans hKi.2.2.2)
    (hq _ hzX).1 (hr _ hzD).1 (hq _ hzX).2 (hr _ hzD).2
  have hbound : 8 * (η * (2 * K + 1)) ≤ ε := by
    convert hηC using 1
    dsimp only [C]
    ring
  exact ⟨h.1.trans ((by
    have hn : 0 ≤ η * (2 * K + 1) := by positivity
    linarith only [hn] : η * (2 * K + 1) ≤ 8 * (η * (2 * K + 1))).trans hbound),
    h.2.trans hbound⟩

theorem retainedScalarProduct_polynomial_eq (q r : ℝ[X]) (z : Fin 5 → ℝ) :
    retainedScalarProduct q.eval r.eval z =
      MvPolynomial.eval z (retainedSeparatedPolynomial q r) := by
  rw [retainedSeparatedPolynomial_eval]
  rfl

end HighDimensionalNeumannPolya
