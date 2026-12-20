module

public import HighDimensionalNeumannPolya.CentralAnalyticDenominator
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
The principal square root for the manuscript's analytic denominator.
Positive real part selects its branch. The quantitative inverse and
weighted outside-factor bounds use its actual square identity.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

theorem principalRoot_square (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  simp only [Complex.sqrt, Complex.cpow_ofNat_inv_pow]

theorem principalRoot_norm_sq (z : ℂ) : ‖Complex.sqrt z‖ ^ 2 = ‖z‖ := by
  rw [← norm_pow, principalRoot_square]

theorem principalRoot_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h
  have he := principalRoot_square z
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
  exact hz he.symm

theorem principalRoot_re_pos {z : ℂ} (hz : 0 < z.re) :
    0 < (Complex.sqrt z).re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  exact Real.sqrt_pos.mpr (by linarith only [hz, norm_nonneg z])

theorem differentiableAt_principalRoot_comp {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hz : 0 < (f z).re) :
    DifferentiableAt ℂ (fun w => Complex.sqrt (f w)) z :=
  (Complex.differentiableAt_sqrt (Or.inl hz)).comp z hf

theorem differentiableAt_inversePrincipalRoot_comp {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hz : 0 < (f z).re) :
    DifferentiableAt ℂ (fun w => (Complex.sqrt (f w))⁻¹) z :=
  (differentiableAt_principalRoot_comp hf hz).inv
    (principalRoot_ne_zero (Complex.slitPlane_ne_zero (Or.inl hz)))

theorem inversePrincipalRoot_norm_le {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hz : δ ^ 2 ≤ z.re) :
    ‖(Complex.sqrt z)⁻¹‖ ≤ δ⁻¹ := by
  have hsq := principalRoot_norm_sq z
  have hδroot : δ ≤ ‖Complex.sqrt z‖ := by
    nlinarith only [hsq, hz, Complex.re_le_norm z, norm_nonneg (Complex.sqrt z)]
  rw [norm_inv]
  exact inv_anti₀ hδ hδroot

theorem principalRoot_weighted_norm_le {z : ℂ} {C F : ℝ}
    (hC : 0 ≤ C) (hF : 0 < F) (hz : ‖z‖ ≤ C ^ 2 * F ^ 2) :
    ‖Complex.sqrt z / (F : ℂ)‖ ≤ C := by
  have hroot : ‖Complex.sqrt z‖ ≤ C * F := by
    have hs := principalRoot_norm_sq z
    nlinarith only [hs, hz, norm_nonneg (Complex.sqrt z), mul_nonneg hC hF.le]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF]
  exact (div_le_iff₀ hF).mpr hroot

theorem ordinaryFrozen_inverseRoot_differentiable (ε : ℝ≥0)
    {δ t l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    {d : ℕ} (r ξ : NeumannProduct.Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * ComplexNeumann.decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u)
    (huε : u ≤ ε * ComplexNeumann.decayWeight j.val) :
    DifferentiableAt ℂ (fun z =>
      (Complex.sqrt (ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ z))⁻¹)
      (Complex.I * u) := by
  have h := (ordinaryFrozenDenominator_upper_bounds ε hδ hδt hl hε hεδ
    r ξ hr j hσ hu huε).1
  have hY := hδ.trans_le (hδt.trans (ComplexNeumann.frozenDSymbol_ge ε t r ξ hr))
  apply differentiableAt_inversePrincipalRoot_comp
    ((differentiable_ordinaryDenominatorPolynomial _ _ _ _).differentiableAt)
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) <
    (ComplexNeumann.frozenDSymbol ε t r ξ) ^ 2 / 2) h

theorem centralFrozen_inverseRoot_differentiable (ε : ℝ≥0)
    {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    {d : ℕ} (r ξ : NeumannProduct.Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * ComplexNeumann.decayWeight i.val) (u : ℝ) :
    DifferentiableAt ℂ (fun z =>
      (Complex.sqrt (centralFrozenDenominatorPolynomial ε t r ξ z))⁻¹)
      ((s : ℂ) + Complex.I * u) := by
  have h := centralFrozenDenominator_upper_re_lower ε t r ξ hs u
  have hY := ht.trans_le (ComplexNeumann.frozenDSymbol_ge ε t r ξ hr)
  apply differentiableAt_inversePrincipalRoot_comp
    ((hasDerivAt_centralDenominatorPolynomial _ _ _).differentiableAt)
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) <
    (ComplexNeumann.frozenDSymbol ε t r ξ) ^ 2) h

end HighDimensionalNeumannPolya
