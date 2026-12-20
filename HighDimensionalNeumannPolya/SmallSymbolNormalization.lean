module

public import HighDimensionalNeumannPolya.SmallMultiplierFrameProjectionTrace
public import HighDimensionalNeumannPolya.HilbertSchmidtPolynomial

/-!
Normalization of an actual small symbol. The symbol and its operator
are scaled literally; the resulting unit bound and commutator control
are proved from the original small error.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def normalizedSmallSymbol (m : BoundedSymbol (Point d)) {η : ℝ}
    (hη : 0 < η) (hm : ∀ ξ, ‖m.symbol ξ‖ ≤ η) : BoundedSymbol (Point d) where
  symbol ξ := ((η⁻¹ : ℝ) : ℂ) * m.symbol ξ
  measurable := measurable_const.mul m.measurable
  bound := 1
  norm_le ξ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη)]
    exact (mul_le_mul_of_nonneg_left (hm ξ) (inv_nonneg.mpr hη.le)).trans_eq
      (inv_mul_cancel₀ hη.ne')

theorem normalizedSmallSymbol_operator (m : BoundedSymbol (Point d)) {η : ℝ}
    (hη : 0 < η) (hm : ∀ ξ, ‖m.symbol ξ‖ ≤ η) :
    (normalizedSmallSymbol m hη hm).operator volume =
      ((η⁻¹ : ℝ) : ℂ) • m.operator volume := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(normalizedSmallSymbol m hη hm).operator_coeFn volume f,
    m.operator_coeFn volume f, Lp.coeFn_smul ((η⁻¹ : ℝ) : ℂ) (m.operator volume f)] with ξ hn hm' hs
  change (normalizedSmallSymbol m hη hm).operator volume f ξ =
    (((η⁻¹ : ℝ) : ℂ) • m.operator volume f) ξ
  rw [hn, hs]
  change (((η⁻¹ : ℝ) : ℂ) * m.symbol ξ) * f ξ =
    ((η⁻¹ : ℝ) : ℂ) * (m.operator volume f ξ)
  rw [hm']
  exact mul_assoc _ _ _

theorem normalizedSmallSymbol_scale_operator (m : BoundedSymbol (Point d)) {η : ℝ}
    (hη : 0 < η) (hm : ∀ ξ, ‖m.symbol ξ‖ ≤ η) :
    (η : ℂ) • (normalizedSmallSymbol m hη hm).operator volume = m.operator volume := by
  rw [normalizedSmallSymbol_operator, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hη.ne', Complex.ofReal_one, one_smul]

theorem BoundedSymbol.norm_operator_le_of_small_symbol (m : BoundedSymbol (Point d)) {η : ℝ}
    (hη : 0 < η) (hm : ∀ ξ, ‖m.symbol ξ‖ ≤ η) : ‖m.operator volume‖ ≤ η := by
  rw [← normalizedSmallSymbol_scale_operator m hη hm, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hη]
  exact (mul_le_mul_of_nonneg_left ((normalizedSmallSymbol m hη hm).norm_operator_le volume)
    hη.le).trans_eq (mul_one η)

theorem normalizedSmallSymbol_commutator (Ω : Opens (Point d))
    (m : BoundedSymbol (Point d)) {η : ℝ} (hη : 0 < η)
    (hm : ∀ ξ, ‖m.symbol ξ‖ ≤ η) :
    positionCommutator Ω (normalizedSmallSymbol m hη hm) =
      ((η⁻¹ : ℝ) : ℂ) • positionCommutator Ω m := by
  change (normalizedSmallSymbol m hη hm).operator volume * positionProjection Ω -
    positionProjection Ω * (normalizedSmallSymbol m hη hm).operator volume =
      ((η⁻¹ : ℝ) : ℂ) • (m.operator volume * positionProjection Ω -
        positionProjection Ω * m.operator volume)
  simp only [normalizedSmallSymbol_operator, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem normalizedSmallSymbol_letter_controlled (Ω : Opens (Point d))
    (m : BoundedSymbol (Point d)) {η : ℝ} (hη : 0 < η)
    (hm : ∀ ξ, ‖m.symbol ξ‖ ≤ η) (C : ℝ≥0) (B : ℝ)
    (hc : IsHilbertSchmidt (positionCommutator Ω m))
    (hnc : hilbertSchmidtNorm (positionCommutator Ω m) ≤ η * C * Real.sqrt B) :
    ProjectionLetterControlled (positionProjection Ω) B
      (symbolProjectionLetter (normalizedSmallSymbol m hη hm) C) := by
  have he := normalizedSmallSymbol_commutator Ω m hη hm
  have hnorm : hilbertSchmidtNorm (positionCommutator Ω (normalizedSmallSymbol m hη hm)) ≤
      C * Real.sqrt B := by
    rw [he, hilbertSchmidtNorm_smul_finite hc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hη)]
    exact (mul_le_mul_of_nonneg_left hnc (inv_nonneg.mpr hη.le)).trans_eq (by
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul])
  change ‖(normalizedSmallSymbol m hη hm).operator volume‖ ≤ 1 ∧
    IsHilbertSchmidt (positionCommutator Ω (normalizedSmallSymbol m hη hm)) ∧
      hilbertSchmidtNorm (positionCommutator Ω (normalizedSmallSymbol m hη hm)) ≤
        C * Real.sqrt B
  exact ⟨(normalizedSmallSymbol m hη hm).norm_operator_le volume,
    he ▸ hc.smul _, hnorm⟩

end HighDimensionalNeumannPolya
