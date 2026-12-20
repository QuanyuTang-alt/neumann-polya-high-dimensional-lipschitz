module

public import HighDimensionalNeumannPolya.OrderedCompactSpectrum
public import HighDimensionalNeumannPolya.PositiveSpectralSubspace
import Mathlib.Tactic.Linarith

/-! Strict thresholds for the ordered compact spectrum.
The first j+1 resolvent eigenvectors give the lower bound. Projection
onto just the first j coordinates gives the converse even at a multiple
eigenvalue. -/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya.CompactSpectral
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {T : H →L[ℂ] H}

private theorem strict_shifted_form_iff (hT : T.IsPositive) {q : ℝ} (hq : 0 < q)
    (x : H) :
    0 < (⟪x, ((q : ℂ) • T - ContinuousLinearMap.id ℂ H) x⟫_ℂ).re ↔
      q⁻¹ * ‖x‖ ^ 2 < (⟪T x, x⟫_ℂ).re := by
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
    inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [← hT.inner_left_eq_inner_right]
  have hi : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [hi, sub_pos, inv_mul_lt_iff₀ hq]

theorem PositiveEigenFamily.lt_index_iff {j : ℕ} (f : PositiveEigenFamily T (j+1))
    (hT : T.IsPositive) {q : ℝ} (hq : 0 < q) :
    (j : ℕ∞) < operatorPositiveIndex ((q : ℂ) • T - ContinuousLinearMap.id ℂ H) ↔
      q⁻¹ < spectralEigenvalue T (j+1) := by
  rw [f.spectralEigenvalue_at_index (Nat.lt_succ_self j)]
  constructor
  · intro h
    obtain ⟨_, ⟨S, hfin, rfl, hS⟩, hj⟩ := lt_sSup_iff.mp h
    let coordinates : S →ₗ[ℂ] (Fin j → ℂ) :=
      { toFun := fun x i => ⟪f.vectors i, (x : H)⟫_ℂ
        map_add' := by intro x y; ext i; simp [inner_add_right]
        map_smul' := by intro c x; ext i; simp [inner_smul_right] }
    have hker : LinearMap.ker coordinates ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simpa using ENat.natCast_lt_natCast.mp hj)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hpos := (strict_shifted_form_iff hT hq (x : H)).mp (hS x hx0)
    have hu := f.maximal j (Nat.lt_succ_self j) x (fun l hl =>
      congrFun (LinearMap.mem_ker.mp hx) (⟨l, hl⟩ : Fin j))
    exact lt_of_mul_lt_mul_right (hpos.trans_le hu) (sq_nonneg _)
  · intro h
    let e (i : Fin (j+1)) : H := f.vectors i
    let S := Submodule.span ℂ (Set.range e)
    have hd : Module.finrank ℂ S = j + 1 := by
      rw [finrank_span_eq_card f.orthonormal.linearIndependent, Fintype.card_fin]
    have hfin : FiniteDimensional ℂ S :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
    refine lt_of_lt_of_le (b := (Module.finrank ℂ S : ℕ∞))
      (ENat.natCast_lt_natCast.mpr (by omega))
      (le_sSup ⟨S, hfin, rfl, ?_⟩)
    intro x hx
    apply (strict_shifted_form_iff hT hq (x : H)).mpr
    have hx0 : (x : H) ≠ 0 := fun hz => hx (Subtype.ext hz)
    refine (mul_lt_mul_of_pos_right h (sq_pos_of_pos (norm_pos_iff.mpr hx0))).trans_le ?_
    exact quadratic_lower_on_eigenspan f.orthonormal (fun i => f.values i)
      (fun i => f.eigenvector i i.isLt)
      (fun i => f.value_le i.isLt (Nat.lt_succ_self j) (Nat.le_of_lt_succ i.isLt))
      x.property

end HighDimensionalNeumannPolya.CompactSpectral
