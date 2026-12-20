module

public import HighDimensionalNeumannPolya.LipschitzDomain
public import HighDimensionalNeumannPolya.ComplexNeumannOperator
public import HighDimensionalNeumannPolya.LipschitzRellich
public import HighDimensionalNeumannPolya.StrictResolventIndex
public import HighDimensionalNeumannPolya.ComplexVariational
public import Mathlib.Order.Interval.Set.Nat

/-! The spectrum on bounded Lipschitz domains, indexed from zero.
The eigenvalues are defined independently of the variational index, using the
shifted resolvent and actual orthonormal eigenvectors. The counting function is
the cardinality of the strict sublevel set of this sequence. -/

@[expose] public noncomputable section

open Set Filter TopologicalSpace
open scoped InnerProductSpace ENNReal

namespace HighDimensionalNeumannPolya.LipschitzDomain
open ComplexNeumann CompactSpectral
variable {d : ℕ} (Ω : LipschitzDomain d)

/-- The j-th eigenvalue of (1 + H_N)⁻¹ in descending order, starting at j = 0. -/
def rho (j : ℕ) : ℝ := spectralEigenvalue (resolvent Ω.domain) (j + 1)

/-- The increasing list of Neumann eigenvalues, with repetitions and initial index 0. -/
def mu (j : ℕ) : ℝ := (Ω.rho j)⁻¹ - 1

/-- Strict spectral count. Each index is counted, including index 0. -/
def N (E : ℝ) : ℕ := {j : ℕ | Ω.mu j < E}.ncard

theorem compact_resolvent : IsCompactOperator (resolvent Ω.domain) :=
  resolvent_compact _ Ω.bounded Ω.boundary

theorem eigenfamily (hd : 0 < d) (n : ℕ) :
    Nonempty (PositiveEigenFamily (resolvent Ω.domain) n) :=
  exists_positive_eigenfamily Ω.compact_resolvent (resolvent_positive _)
    (resolvent_strictPositive _) (not_moduleFinite_L2 hd Ω.nonempty) n

theorem rho_eq {n j : ℕ} (f : PositiveEigenFamily (resolvent Ω.domain) n) (hj : j < n) :
    Ω.rho j = f.values j := f.spectralEigenvalue_at_index hj

theorem rho_pos (hd : 0 < d) (j : ℕ) : 0 < Ω.rho j := by
  obtain ⟨f⟩ := Ω.eigenfamily hd (j+1)
  rw [Ω.rho_eq f (Nat.lt_succ_self j)]
  exact f.positive _ (Nat.lt_succ_self j)

theorem rho_le_one (hd : 0 < d) (j : ℕ) : Ω.rho j ≤ 1 := by
  obtain ⟨f⟩ := Ω.eigenfamily hd (j+1)
  have hj := Nat.lt_succ_self j
  have hn : ‖f.vectors j‖ = 1 := f.orthonormal.norm_eq_one ⟨j, hj⟩
  have h := (resolvent Ω.domain).le_opNorm (f.vectors j)
  rw [f.eigenvector _ hj, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (f.positive _ hj), hn, mul_one, mul_one] at h
  rw [Ω.rho_eq f hj]
  exact h.trans (norm_resolvent_le_one _)

theorem mu_nonneg (hd : 0 < d) (j : ℕ) : 0 ≤ Ω.mu j :=
  sub_nonneg.mpr ((one_le_inv₀ (Ω.rho_pos hd j)).mpr (Ω.rho_le_one hd j))

theorem mu_monotone (hd : 0 < d) : Monotone Ω.mu := by
  intro i j hij
  obtain ⟨f⟩ := Ω.eigenfamily hd (j+1)
  apply sub_le_sub_right
  apply inv_anti₀ (Ω.rho_pos hd j)
  rw [Ω.rho_eq f (Nat.lt_succ_self j), Ω.rho_eq f (Nat.lt_succ_of_le hij)]
  exact f.value_le (Nat.lt_succ_of_le hij) (Nat.lt_succ_self j) hij

theorem mu_tendsto_atTop (hd : 0 < d) : Tendsto Ω.mu atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let M := max b 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have h := eventually_spectralEigenvalue_lt Ω.compact_resolvent (resolvent_positive _)
    (resolvent_strictPositive _) (not_moduleFinite_L2 hd Ω.nonempty) (inv_pos.mpr hM)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with j hj
  have h' := inv_anti₀ (Ω.rho_pos hd j) (show Ω.rho j ≤ M⁻¹ from hj.le)
  rw [inv_inv] at h'
  unfold mu
  dsimp [M] at h'
  linarith [le_max_left b 0]

theorem mu_shift_inv (j : ℕ) : (Ω.mu j + 1)⁻¹ = Ω.rho j := by
  rw [mu, sub_add_cancel, inv_inv]

theorem family_mem_eigenspace (hd : 0 < d) {n j : ℕ}
    (f : PositiveEigenFamily (resolvent Ω.domain) n) (hj : j < n) :
    f.vectors j ∈ ComplexNeumann.neumannOperatorEigenspace Ω.domain (Ω.mu j) := by
  have h := Ω.mu_nonneg hd j
  rw [ComplexNeumann.neumannOperatorEigenspace_eq_resolvent _ _ (by linarith),
    Module.End.mem_eigenspace_iff, ← Complex.ofReal_inv]
  change resolvent Ω.domain (f.vectors j) = (((Ω.mu j + 1)⁻¹ : ℝ) : ℂ) • f.vectors j
  rw [Ω.mu_shift_inv, Ω.rho_eq f hj, f.eigenvector _ hj]

theorem mu_attained (hd : 0 < d) (j : ℕ) :
    ∃ u : ComplexNeumann.L2 Ω.domain, u ≠ 0 ∧
      ∃ hu : u ∈ (ComplexNeumann.neumannOperator Ω.domain).domain,
        ComplexNeumann.neumannOperator Ω.domain ⟨u, hu⟩ = (Ω.mu j : ℂ) • u := by
  obtain ⟨f⟩ := Ω.eigenfamily hd (j+1)
  have hj := Nat.lt_succ_self j
  exact ⟨f.vectors j, f.orthonormal.ne_zero ⟨j, hj⟩,
    (mem_neumannOperatorEigenspace_iff _ _ _).mp (Ω.family_mem_eigenspace hd f hj)⟩

theorem mu_lt_iff_lt_count (hd : 0 < d) (j : ℕ) {E : ℝ} (hE : 0 < E) :
    Ω.mu j < E ↔ (j : ℕ∞) < count Ω.domain E := by
  obtain ⟨f⟩ := Ω.eigenfamily hd (j+1)
  rw [count, spectralSubspace, ← operatorPositiveIndex_eq_spectral_dimension _
    (shiftedResolvent_selfAdjoint Ω.domain E), shiftedGram_adjoint_eq_resolvent,
    f.lt_index_iff (resolvent_positive _) (by linarith : 0 < E + 1)]
  change (Ω.rho j)⁻¹ - 1 < E ↔ (E + 1)⁻¹ < Ω.rho j
  rw [sub_lt_iff_lt_add, inv_lt_iff_one_lt_mul₀' (Ω.rho_pos hd j),
    inv_lt_iff_one_lt_mul₀ (by linarith : 0 < E + 1)]

theorem finite_strict_sublevel (hd : 0 < d) (E : ℝ) :
    {j : ℕ | Ω.mu j < E}.Finite := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((Ω.mu_tendsto_atTop hd).eventually (eventually_ge_atTop E))
  exact (Set.finite_Iio m).subset fun j hj => lt_of_not_ge fun h => (hm _ h).not_gt hj

theorem count_ne_top (hd : 0 < d) {E : ℝ} (hE : 0 < E) : count Ω.domain E ≠ ⊤ := by
  obtain ⟨j, hj⟩ := ((Ω.mu_tendsto_atTop hd).eventually (eventually_ge_atTop E)).exists
  intro htop
  exact hj.not_gt ((Ω.mu_lt_iff_lt_count hd j hE).mpr (htop.symm ▸ ENat.natCast_lt_top j))

theorem strict_sublevel (hd : 0 < d) {E : ℝ} (hE : 0 < E) :
    {j : ℕ | Ω.mu j < E} = Set.Iio (count Ω.domain E).toNat := by
  ext j
  rw [Set.mem_ofPred_eq, Set.mem_Iio, Ω.mu_lt_iff_lt_count hd j hE,
    ← ENat.natCast_lt_natCast (n := j), ENat.natCast_toNat (Ω.count_ne_top hd hE)]

theorem N_eq_count (hd : 0 < d) {E : ℝ} (hE : 0 < E) :
    (Ω.N E : ℕ∞) = count Ω.domain E := by
  rw [N, Ω.strict_sublevel hd hE, Set.ncard_Iio_nat, ENat.natCast_toNat (Ω.count_ne_top hd hE)]

theorem N_eq_formIndex (hd : 0 < d) {E : ℝ} (hE : 0 < E) :
    (Ω.N E : ℕ∞) = ComplexNeumann.formIndex Ω.domain E := by
  rw [Ω.N_eq_count hd hE, count_eq_formIndex _ hE]

theorem mu_lt_iff_lt_N (hd : 0 < d) (j : ℕ) {E : ℝ} (hE : 0 < E) :
    Ω.mu j < E ↔ j < Ω.N E := by
  rw [Ω.mu_lt_iff_lt_count hd j hE, ← Ω.N_eq_count hd hE, ENat.natCast_lt_natCast]

end HighDimensionalNeumannPolya.LipschitzDomain
