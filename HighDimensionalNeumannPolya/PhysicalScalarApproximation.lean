module

public import HighDimensionalNeumannPolya.PhysicalSymbolDerivatives
public import Mathlib.Data.Fin.VecNotation

/-!
The five retained scalar coordinates and their actual physical
directional derivative. A small scalar C1 error stays small in the
normalized directional estimates: only the directional momentum
coordinate occurs, with no full momentum norm or dimension factor.
-/

@[expose] public noncomputable section

open Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalScalarCoordinates (ε : ℝ≥0) (p t : ℝ) (r y : Point d) : Fin 5 → ℝ :=
  ![p - ‖y‖ ^ 2, physicalRegularization ε y, ⟪y, r⟫_ℝ, t, ‖r‖ ^ 2]

theorem contDiff_physicalScalarCoordinates (ε : ℝ≥0) (p t : ℝ) (r : Point d) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (physicalScalarCoordinates ε p t r) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : Point d => p - ‖z‖ ^ 2)
    exact contDiff_const.sub (contDiff_id.norm_sq ℝ)
  · exact contDiff_physicalRegularization ε
  · exact contDiff_id.inner ℝ contDiff_const
  · exact contDiff_const
  · exact contDiff_const

theorem physicalScalarCoordinates_fderiv_apply (ε : ℝ≥0)
    (p t : ℝ) (r y e : Point d) :
    fderiv ℝ (physicalScalarCoordinates ε p t r) y e =
      ![-2 * ⟪y, e⟫_ℝ, fderiv ℝ (physicalRegularization ε) y e, ⟪e, r⟫_ℝ, 0, 0] := by
  have hdiff := (contDiff_physicalScalarCoordinates ε p t r).differentiable (by norm_num) y
  funext i
  have he : (fderiv ℝ (physicalScalarCoordinates ε p t r) y e) i =
      fderiv ℝ (fun z => physicalScalarCoordinates ε p t r z i) y e := by
    rw [fderiv_apply hdiff i]
    rfl
  rw [he]
  fin_cases i
  · change fderiv ℝ (fun z : Point d => p - ‖z‖ ^ 2) y e = -2 * ⟪y, e⟫_ℝ
    rw [((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub p).fderiv]
    simp only [neg_apply, two_smul, add_apply, innerSL_apply_apply]
    ring
  · rfl
  · change fderiv ℝ (fun z : Point d => ⟪z, r⟫_ℝ) y e = ⟪e, r⟫_ℝ
    have hc : fderiv ℝ (fun _ : Point d => r) y = 0 := by
      change fderiv ℝ (Function.const (Point d) r) y = 0
      rw [fderiv_const]
      rfl
    have hi := fderiv_inner_apply ℝ (differentiableAt_id (x := y))
      (differentiableAt_const r (x := y)) e
    rw [hc] at hi
    simpa only [id_eq, zero_apply, inner_zero_right,
      fderiv_id, ContinuousLinearMap.id_apply, zero_add] using hi
  · change fderiv ℝ (Function.const (Point d) t) y e = _
    rw [fderiv_const]
    rfl
  · change fderiv ℝ (Function.const (Point d) (‖r‖ ^ 2)) y e = _
    rw [fderiv_const]
    rfl

theorem physicalScalarCoordinates_direction_norm_le (ε : ℝ≥0)
    (p t : ℝ) (r y e : Point d) (he : ‖e‖ = 1) :
    ‖fderiv ℝ (physicalScalarCoordinates ε p t r) y e‖ ≤
      2 * |⟪y, e⟫_ℝ| + 40 * ε + ‖r‖ := by
  rw [physicalScalarCoordinates_fderiv_apply]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change ‖-2 * ⟪y, e⟫_ℝ‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hε : 0 ≤ 40 * (ε : ℝ) := by positivity
    linarith only [hε, norm_nonneg r]
  · change ‖fderiv ℝ (physicalRegularization ε) y e‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (physicalRegularization_direction_le ε y e he).trans
      (by linarith only [abs_nonneg ⟪y, e⟫_ℝ, norm_nonneg r])
  · change ‖⟪e, r⟫_ℝ‖ ≤ _
    rw [Real.norm_eq_abs]
    have h := abs_real_inner_le_norm e r
    rw [he, one_mul] at h
    exact h.trans (by
      have hε : 0 ≤ 40 * (ε : ℝ) := by positivity
      linarith only [hε, abs_nonneg ⟪y, e⟫_ℝ])
  · change ‖(0 : ℝ)‖ ≤ _
    rw [norm_zero]
    positivity
  · change ‖(0 : ℝ)‖ ≤ _
    rw [norm_zero]
    positivity

theorem physicalScalarApproximation_direction_le {F : (Fin 5 → ℝ) → ℝ}
    (ε : ℝ≥0) (p t : ℝ) (r y e : Point d) (he : ‖e‖ = 1)
    (hF : DifferentiableAt ℝ F (physicalScalarCoordinates ε p t r y))
    {η : ℝ} (hη : 0 ≤ η)
    (hn : ‖fderiv ℝ F (physicalScalarCoordinates ε p t r y)‖ ≤ η) :
    |fderiv ℝ (fun z => F (physicalScalarCoordinates ε p t r z)) y e| ≤
      η * (2 * |⟪y, e⟫_ℝ| + 40 * ε + ‖r‖) := by
  have hc := hF.hasFDerivAt.comp y
    ((contDiff_physicalScalarCoordinates ε p t r).differentiable
      (by norm_num) y).hasFDerivAt
  change HasFDerivAt (fun z => F (physicalScalarCoordinates ε p t r z)) _ y at hc
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]
  have h := ContinuousLinearMap.le_opNorm (fderiv ℝ F (physicalScalarCoordinates ε p t r y))
    (fderiv ℝ (physicalScalarCoordinates ε p t r) y e)
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul hn (physicalScalarCoordinates_direction_norm_le ε p t r y e he)
    (norm_nonneg _) hη)

end HighDimensionalNeumannPolya
