module

public import HighDimensionalNeumannPolya.GridLimit
public import HighDimensionalNeumannPolya.GridSource

/-! Rescale all sampled position coefficients by a common factor
tending to one so the positive coefficient is a contraction. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter Metric
open scoped Topology
variable {A : Set (Point d)}
namespace Quadrature
variable (Q : Quadrature A)
variable (C : GridSource d)

def factor := (max 1 ‖Q.raw.mat C.p‖)⁻¹

def grid : GridBand d Q.ι Q.space :=
  ⟨Q.basis,Q.ξ,fun i => Real.sqrt (Q.factor C) * Q.weight i⟩

theorem factor_pos : 0 < Q.factor C := inv_pos.mpr (lt_max_of_lt_left zero_lt_one)
theorem factor_le : Q.factor C ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)

theorem grid_weight (i : Q.ι) :
    (Q.grid C).w i ^ 2 = Q.factor C * volume.real (Q.cell i) := by
  change (Real.sqrt _ * _)^2 = _
  rw [mul_pow,Real.sq_sqrt (Q.factor_pos C).le,Q.weight_sq]

theorem grid_mat (f : Point d → ℂ) :
    (Q.grid C).mat f = (Q.factor C : ℂ) • Q.raw.mat f := by
  apply gridEntry_ext Q.basis
  intro i j
  change gridEntry Q.basis (gridPosition Q.basis Q.ξ (Q.grid C).w (Q.grid C).w f) i j = _
  rw [gridPosition_entry,gridEntry,smul_apply,inner_smul_right]
  change _ = _ * gridEntry Q.basis (gridPosition Q.basis Q.ξ Q.weight Q.weight f) i j
  rw [gridPosition_entry]
  simp only [grid,Complex.ofReal_mul]
  have h := congrArg Complex.ofReal (Real.sq_sqrt (Q.factor_pos C).le)
  rw [Complex.ofReal_pow] at h
  linear_combination ((Q.weight i:ℂ) * 𝓕 f (Q.ξ i-Q.ξ j) * (Q.weight j:ℂ)) * h

theorem grid_norm : ‖(Q.grid C).mat C.p‖ ≤ 1 := by
  rw [Q.grid_mat,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Q.factor_pos C),
    factor,inv_mul_le_iff₀ (lt_max_of_lt_left zero_lt_one),mul_one]
  exact le_max_right _ _

theorem grid_mass : gridMassNorm (Q.grid C).w ^ 2 ≤ volume.real A := by
  rw [gridMassNorm,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [Q.grid_weight,← Finset.mul_sum]
  have he := Q.sum_one
  simp only [sum,mul_one] at he
  rw [he]
  exact mul_le_of_le_one_left measureReal_nonneg (Q.factor_le C)

end Quadrature

theorem window_position_bound (ha : IsCompact A) (C : GridSource d) :
    ‖windowOperator ha (spatialCutoffPositionSymbol C.cut)‖ ≤ 1 := by
  have h : ‖(windowSymbol ha).operator volume‖ ≤ 1 := (windowSymbol ha).norm_operator_le _
  have g : ‖fourierConjugateSymbol (spatialCutoffPositionSymbol C.cut)‖ ≤ 1 :=
    norm_fourierConjugateSymbol_le _
  exact (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul h g (norm_nonneg _) zero_le_one))
      h (norm_nonneg _) (by norm_num)).trans (by norm_num))

variable {R : ℕ → Quadrature A}

theorem Fine.factor (h : Fine R) (C : GridSource d) :
    Tendsto (fun n => (R n).factor C) atTop (𝓝 1) := by
  have h' := tendsto_const_nhds (x:=(1:ℝ)) |>.max
    (h.raw (R 0).compact (spatialCutoffPositionSymbol C.cut) C.int_p C.p_real).norm
  rw [max_eq_left (window_position_bound _ _)] at h'
  simpa only [inv_one] using! h'.inv₀ one_ne_zero

theorem Fine.grid (h : Fine R) (ha : IsCompact A) (C : GridSource d)
    (m : BoundedSymbol (Point d)) (hi : Integrable m.symbol)
    (hr : ∀ y, (starRingEnd ℂ) (m.symbol y) = m.symbol y) :
    GridLimit R (fun n => ((R n).grid C).mat m.symbol) (windowOperator ha m) := by
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp (h.factor C)
  exact ((h.raw ha m hi hr).vary hc).congr (fun n => ((R n).grid_mat C _).symm)
    (by rw [Complex.ofReal_one,one_smul])

end HighDimensionalNeumannPolya
