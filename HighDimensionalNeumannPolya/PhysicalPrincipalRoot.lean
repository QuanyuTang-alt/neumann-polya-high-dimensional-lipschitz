module

public import HighDimensionalNeumannPolya.AnalyticDenominatorRoot
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
Actual real directional derivatives of the complex principal root and
its inverse. The derivative bound follows from the exact square identity,
and so does not depend on a choice of a fractional-power formula.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem contDiffAt_principalRoot_real {z : ℂ} (hz : 0 < z.re) {n : ℕ∞} :
    ContDiffAt ℝ n Complex.sqrt z := by
  have ha := Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane
  exact (ha z (Or.inl hz)).contDiffAt.restrict_scalars ℝ

theorem contDiff_principalRoot_physical {q : Point d → ℂ} {n : ℕ∞}
    (hq : ContDiff ℝ n q) (hpos : ∀ y, 0 < (q y).re) :
    ContDiff ℝ n (fun y => Complex.sqrt (q y)) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    (contDiffAt_principalRoot_real (hpos y)).comp y hq.contDiffAt

theorem contDiff_inversePrincipalRoot_physical {q : Point d → ℂ} {n : ℕ∞}
    (hq : ContDiff ℝ n q) (hpos : ∀ y, 0 < (q y).re) :
    ContDiff ℝ n (fun y => (Complex.sqrt (q y))⁻¹) :=
  (contDiff_principalRoot_physical hq hpos).inv fun y =>
    principalRoot_ne_zero (Complex.slitPlane_ne_zero (Or.inl (hpos y)))

theorem differentiableAt_principalRoot_physical {q : Point d → ℂ} {y : Point d}
    (hq : DifferentiableAt ℝ q y) (hpos : 0 < (q y).re) :
    DifferentiableAt ℝ (fun z => Complex.sqrt (q z)) y :=
  ((Complex.differentiableAt_sqrt (Or.inl hpos)).restrictScalars ℝ).comp y hq

theorem differentiable_inversePrincipalRoot_physical {q : Point d → ℂ}
    (hq : Differentiable ℝ q) (hpos : ∀ y, 0 < (q y).re) :
    Differentiable ℝ (fun y => (Complex.sqrt (q y))⁻¹) := by
  intro y
  exact (differentiableAt_principalRoot_physical (hq y) (hpos y)).inv
    (principalRoot_ne_zero (Complex.slitPlane_ne_zero (Or.inl (hpos y))))

theorem principalRoot_physical_derivative_square {q : Point d → ℂ} {y : Point d}
    (hq : DifferentiableAt ℝ q y) (hpos : 0 < (q y).re) (e : Point d) :
    2 * Complex.sqrt (q y) *
      fderiv ℝ (fun z => Complex.sqrt (q z)) y e = fderiv ℝ q y e := by
  have hr := differentiableAt_principalRoot_physical hq hpos
  have hs := hr.hasFDerivAt.pow 2
  have he : (fun z => Complex.sqrt (q z) ^ 2) = q :=
    funext fun z => principalRoot_square (q z)
  rw [he] at hs
  have h := congrArg (fun L : Point d →L[ℝ] ℂ => L e) hs.fderiv
  simpa only [smul_apply, smul_eq_mul, two_smul, pow_one,
    show (2 : ℕ) - 1 = 1 from rfl, ← two_mul] using h.symm

theorem inversePrincipalRoot_physical_derivative_le {q : Point d → ℂ}
    {y : Point d} {δ : ℝ} (hδ : 0 < δ) (hq : DifferentiableAt ℝ q y)
    (hreal : δ ^ 2 ≤ (q y).re) (e : Point d) :
    ‖fderiv ℝ (fun z => (Complex.sqrt (q z))⁻¹) y e‖ ≤
      (δ⁻¹) ^ 3 * ‖fderiv ℝ q y e‖ := by
  have hpos : 0 < (q y).re := (sq_pos_of_pos hδ).trans_le hreal
  have hr := differentiableAt_principalRoot_physical hq hpos
  have hne := principalRoot_ne_zero (Complex.slitPlane_ne_zero (Or.inl hpos))
  have hroot : δ ≤ ‖Complex.sqrt (q y)‖ := by
    have hs := principalRoot_norm_sq (q y)
    nlinarith only [hs, hreal, Complex.re_le_norm (q y),
      norm_nonneg (Complex.sqrt (q y))]
  have hs := principalRoot_physical_derivative_square hq hpos e
  have hn : 2 * ‖Complex.sqrt (q y)‖ *
      ‖fderiv ℝ (fun z => Complex.sqrt (q z)) y e‖ = ‖fderiv ℝ q y e‖ := by
    have h := congrArg norm hs
    simpa only [norm_mul, Complex.norm_two] using h
  have hdr : ‖fderiv ℝ (fun z => Complex.sqrt (q z)) y e‖ ≤
      δ⁻¹ * ‖fderiv ℝ q y e‖ := by
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hδ).mpr
    have h := mul_le_mul_of_nonneg_right hroot
      (norm_nonneg (fderiv ℝ (fun z => Complex.sqrt (q z)) y e))
    nlinarith only [h, hn, norm_nonneg (fderiv ℝ q y e)]
  have hi := ((hasDerivAt_inv hne).hasFDerivAt.restrictScalars ℝ).comp y hr.hasFDerivAt
  change HasFDerivAt (fun z => (Complex.sqrt (q z))⁻¹) _ y at hi
  rw [hi.fderiv]
  change ‖fderiv ℝ (fun z => Complex.sqrt (q z)) y e •
    (-((Complex.sqrt (q y) ^ 2)⁻¹))‖ ≤ _
  rw [norm_smul, norm_neg, norm_inv, norm_pow, mul_comm]
  have hiv : ‖Complex.sqrt (q y)‖⁻¹ ≤ δ⁻¹ :=
    inv_anti₀ hδ hroot
  have hsiv := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hiv 2
  rw [inv_pow] at hsiv
  calc
    _ ≤ (δ⁻¹) ^ 2 * (δ⁻¹ * ‖fderiv ℝ q y e‖) :=
      mul_le_mul hsiv hdr (norm_nonneg _) (pow_nonneg (inv_pos.mpr hδ).le 2)
    _ = (δ⁻¹) ^ 3 * ‖fderiv ℝ q y e‖ := by ring

end HighDimensionalNeumannPolya
