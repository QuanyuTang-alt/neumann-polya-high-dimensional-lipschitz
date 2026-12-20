module

public import HighDimensionalNeumannPolya.LipschitzMultiplicity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The Neumann nullspace on a connected Lipschitz domain.
Constants are in the form domain, and the zero-gradient theorem gives
the converse. Consequently zero occurs exactly once in the ordered list. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Distributions

namespace HighDimensionalNeumannPolya.LipschitzDomain
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} (Ω : LipschitzDomain d)

abbrev restrictedVolume := volume.restrict (Ω.domain : Set (Point d))

theorem finiteVolume : IsFiniteMeasure Ω.restrictedVolume :=
  isFiniteMeasure_restrict.mpr Ω.volume_lt_top.ne

/-- The function with constant value one on Ω. -/
def unitFunction : ComplexNeumann.L2 Ω.domain :=
  let _ := Ω.finiteVolume
  Lp.const 2 Ω.restrictedVolume (1 : ℂ)

theorem unitFunction_ae : ∀ᵐ x ∂Ω.restrictedVolume, Ω.unitFunction x = 1 := by
  have := Ω.finiteVolume
  exact Lp.coeFn_const 2 Ω.restrictedVolume (1 : ℂ)

theorem unitFunction_ne_zero : Ω.unitFunction ≠ 0 := by
  have := Ω.finiteVolume
  apply norm_pos_iff.mp
  rw [unitFunction, Lp.norm_const' _ _ _ (by norm_num) (by norm_num), norm_one,
    one_mul, measureReal_def, restrictedVolume, Measure.restrict_apply_univ]
  exact Real.rpow_pos_of_pos Ω.vol_pos _

theorem unitFunction_weakGradient :
    ComplexNeumann.IsWeakGradient Ω.unitFunction 0 := by
  intro i φ
  have htest := NeumannProduct.integration_by_parts_lipschitz
    (f := fun _ : Point d => (1 : ℝ)) (LipschitzWith.const _) φ i
  have hd (x v : Point d) : lineDeriv ℝ (fun _ : Point d => (1 : ℝ)) x v = 0 := by
    rw [(differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv]
    simp
  simp only [hd, one_mul, zero_mul, integral_zero, neg_zero] at htest
  have hleft : (∫ x in (Ω.domain : Set (Point d)),
      fderiv ℝ φ x (EuclideanSpace.single i 1) • Ω.unitFunction x) =
      (↑(∫ x in (Ω.domain : Set (Point d)),
        fderiv ℝ φ x (EuclideanSpace.single i 1)) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [Ω.unitFunction_ae] with x hx
    rw [hx, Complex.real_smul, mul_one]
  have hr : (∫ x in (Ω.domain : Set (Point d)), φ x • (0 : ComplexNeumann.L2 Ω.domain) x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℂ 2 Ω.restrictedVolume] with x hx
    rw [hx, Pi.zero_apply, smul_zero]
  change _ = -(∫ x in (Ω.domain : Set (Point d)), φ x • (0 : ComplexNeumann.L2 Ω.domain) x)
  rw [hleft, htest, Complex.ofReal_zero, hr, neg_zero]

theorem unitFunction_mem : Ω.unitFunction ∈ Ω.eigenspace 0 := by
  let u : ComplexNeumann.Sobolev Ω.domain :=
    ⟨WithLp.toLp 2 (Ω.unitFunction, (0 : GradientL2 Ω.domain)), Ω.unitFunction_weakGradient⟩
  have hgu : gradient Ω.domain u = 0 := rfl
  rw [eigenspace, mem_neumannOperatorEigenspace_iff, Complex.ofReal_zero, zero_smul]
  apply (ComplexNeumann.neumannOperator_form_representation Ω.domain u 0).mpr
  intro v
  rw [ComplexNeumann.energy, hgu, inner_zero_right, inner_zero_right]

theorem nullspace_eq_span :
    Ω.eigenspace 0 = Submodule.span ℂ ({Ω.unitFunction} : Set (ComplexNeumann.L2 Ω.domain)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr Ω.unitFunction_mem))
  intro x hx
  obtain ⟨hxdom, hzero⟩ := (mem_neumannOperatorEigenspace_iff _ _ _).mp hx
  rw [Complex.ofReal_zero, zero_smul] at hzero
  obtain ⟨v, hv, hw⟩ := operator_form_witness Ω.domain ⟨x, hxdom⟩
  have hgrad : gradient Ω.domain v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change ComplexNeumann.energy v v = 0
    rw [hw, hzero, inner_zero_right]
  obtain ⟨c, hc⟩ := ae_eq_const_of_gradient_eq_zero Ω.connected v hgrad
  change value Ω.domain v = x at hv
  rw [hv] at hc
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c, Lp.ext ?_⟩
  filter_upwards [hc, Ω.unitFunction_ae, Lp.coeFn_smul c Ω.unitFunction] with y hy h1 hsm
  rw [hsm, Pi.smul_apply, h1, hy, smul_eq_mul, mul_one]

theorem nullity : Module.finrank ℂ (Ω.eigenspace 0) = 1 := by
  rw [Ω.nullspace_eq_span, finrank_span_singleton Ω.unitFunction_ne_zero]

theorem mu_zero (hd : 0 < d) : Ω.mu 0 = 0 := by
  have hn : Ω.eigenspace 0 ≠ ⊥ := by
    intro h
    have h1 := Ω.nullity
    rw [h, finrank_bot] at h1
    exact Nat.zero_ne_one h1
  obtain ⟨j, hj⟩ := (Ω.eigenvalue_iff_indexed hd le_rfl).mp hn
  exact le_antisymm ((Ω.mu_monotone hd (Nat.zero_le j)).trans_eq hj) (Ω.mu_nonneg hd _)

theorem mu_eq_zero_iff (hd : 0 < d) (j : ℕ) : Ω.mu j = 0 ↔ j = 0 := by
  have h := (Ω.multiplicity hd (s := 0) le_rfl).2.symm.trans Ω.nullity
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h
  have h0 : 0 ∈ {k : ℕ | Ω.mu k = 0} := Ω.mu_zero hd
  rw [ha, Set.mem_singleton_iff] at h0
  change j ∈ {k : ℕ | Ω.mu k = 0} ↔ _
  rw [ha, Set.mem_singleton_iff, ← h0]

theorem mu_pos (hd : 0 < d) {j : ℕ} (hj : 1 ≤ j) : 0 < Ω.mu j :=
  lt_of_le_of_ne (Ω.mu_nonneg hd j) (Ne.symm (mt (Ω.mu_eq_zero_iff hd j).mp (by omega)))

theorem one_le_N (hd : 0 < d) {E : ℝ} (hE : 0 < E) : 1 ≤ Ω.N E :=
  (Ω.mu_lt_iff_lt_N hd 0 hE).mp ((Ω.mu_zero hd).trans_lt hE)

end HighDimensionalNeumannPolya.LipschitzDomain
