module

public import HighDimensionalNeumannPolya.LipschitzSpectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The fibre of each spectral value indexes an orthonormal basis of the
actual operator eigenspace. All dimensions are complex dimensions. -/

@[expose] public noncomputable section

open Set Filter
open scoped InnerProductSpace ComplexConjugate

namespace HighDimensionalNeumannPolya.LipschitzDomain
open ComplexNeumann CompactSpectral

variable {d : ℕ} (Ω : LipschitzDomain d)

abbrev eigenspace (s : ℝ) := neumannOperatorEigenspace Ω.domain s

theorem orthogonal_eigenspaces {s t : ℝ} (hst : s ≠ t)
    {x y : ComplexNeumann.L2 Ω.domain}
    (hx : x ∈ Ω.eigenspace s) (hy : y ∈ Ω.eigenspace t) : ⟪x, y⟫_ℂ = 0 := by
  obtain ⟨hu, hu'⟩ := (mem_neumannOperatorEigenspace_iff _ _ _).mp hx
  obtain ⟨hv, hv'⟩ := (mem_neumannOperatorEigenspace_iff _ _ _).mp hy
  have h := ComplexNeumann.neumannOperator_formalAdjoint Ω.domain ⟨x, hu⟩ ⟨y, hv⟩
  change ⟪ComplexNeumann.neumannOperator Ω.domain ⟨x, hu⟩, y⟫_ℂ =
    ⟪x, ComplexNeumann.neumannOperator Ω.domain ⟨y, hv⟩⟫_ℂ at h
  rw [hu', hv', inner_smul_left, Complex.conj_ofReal, inner_smul_right] at h
  exact (mul_eq_zero.mp (by rw [sub_mul, h, sub_self] :
    ((s : ℂ) - (t : ℂ)) * ⟪x, y⟫_ℂ = 0)).resolve_left
      (sub_ne_zero.mpr (by exact_mod_cast hst))

theorem finite_fibre (hd : 0 < d) (s : ℝ) : {j | Ω.mu j = s}.Finite :=
  (Ω.finite_strict_sublevel hd (s+1)).subset (fun _ hj => by
    change Ω.mu _ = s at hj
    exact lt_of_eq_of_lt hj (lt_add_one s))

/-- Every eigenvector with eigenvalue s is in the span of those family
members with eigenvalue s, once the family reaches a larger level. -/
theorem eigenbasis_at (hd : 0 < d) {s : ℝ} (hs : 0 ≤ s) :
    ∃ e : {j : ℕ // Ω.mu j = s} → ComplexNeumann.L2 Ω.domain,
      Orthonormal ℂ e ∧ Submodule.span ℂ (Set.range e) = Ω.eigenspace s := by
  obtain ⟨n, hn⟩ := ((Ω.mu_tendsto_atTop hd).eventually (eventually_gt_atTop s)).exists
  change s < Ω.mu n at hn
  obtain ⟨f⟩ := Ω.eigenfamily hd (n+1)
  let I := {j : ℕ | Ω.mu j = s}
  let : Fintype I := (Ω.finite_fibre hd s).fintype
  have hi (i : I) : i.val < n := by
    by_contra! h
    exact hn.not_ge ((Ω.mu_monotone hd h).trans_eq i.property)
  let e (i : I) := f.vectors i.val
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i k
    simpa only [e, Subtype.ext_iff] using
      f.orthogonal i.val (Nat.lt_succ_of_lt (hi i)) k.val (Nat.lt_succ_of_lt (hi k))
  let S := Submodule.span ℂ (Set.range e)
  have hfin : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  have hS : S ≤ Ω.eigenspace s := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hx := Ω.family_mem_eigenspace hd f (Nat.lt_succ_of_lt (hi i))
    rw [show Ω.mu i.val = s from i.property] at hx
    exact hx
  refine ⟨e, he, le_antisymm hS ?_⟩
  intro u hu
  let z := u - S.starProjection u
  have hz : z ∈ Ω.eigenspace s :=
    (Ω.eigenspace s).sub_mem hu (hS (S.starProjection_apply_mem u))
  have ho : z ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hperp (l : ℕ) (hl : l < n) : ⟪f.vectors l, z⟫_ℂ = 0 := by
    by_cases heq : Ω.mu l = s
    · exact (Submodule.mem_orthogonal _ _).mp ho (e ⟨l, heq⟩)
        (Submodule.subset_span ⟨⟨l, heq⟩, rfl⟩)
    · exact Ω.orthogonal_eigenspaces heq
        (Ω.family_mem_eigenspace hd f (Nat.lt_succ_of_lt hl)) hz
  have hmax := f.maximal n (Nat.lt_succ_self n) z hperp
  have hres : resolvent Ω.domain z = (((s+1)⁻¹ : ℝ) : ℂ) • z := by
    rw [eigenspace, neumannOperatorEigenspace_eq_resolvent _ _ (by linarith),
      Module.End.mem_eigenspace_iff, ← Complex.ofReal_inv] at hz
    exact hz
  have heq : (⟪resolvent Ω.domain z, z⟫_ℂ).re = (s+1)⁻¹ * ‖z‖ ^ 2 := by
    rw [hres, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg ((s+1)⁻¹ * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) z)
  rw [heq, ← Ω.rho_eq f (Nat.lt_succ_self n), ← Ω.mu_shift_inv] at hmax
  have hlt : (Ω.mu n + 1)⁻¹ < (s+1)⁻¹ :=
    (inv_lt_inv₀ (by linarith) (by linarith)).mpr (by linarith)
  have hz0 : z = 0 := by
    by_contra h
    exact (mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (norm_pos_iff.mpr h))).not_ge hmax
  exact (sub_eq_zero.mp hz0).symm ▸ S.starProjection_apply_mem u

theorem multiplicity (hd : 0 < d) {s : ℝ} (hs : 0 ≤ s) :
    FiniteDimensional ℂ (Ω.eigenspace s) ∧
      Module.finrank ℂ (Ω.eigenspace s) = {j : ℕ | Ω.mu j = s}.ncard := by
  obtain ⟨e, he, hspan⟩ := Ω.eigenbasis_at hd hs
  let : Fintype {j : ℕ | Ω.mu j = s} := (Ω.finite_fibre hd s).fintype
  rw [← hspan]
  refine ⟨FiniteDimensional.span_of_finite ℂ (Set.finite_range e), ?_⟩
  rw [finrank_span_eq_card he.linearIndependent, ← Nat.card_eq_fintype_card]
  rfl

theorem eigenvalue_iff_indexed (hd : 0 < d) {s : ℝ} (hs : 0 ≤ s) :
    Ω.eigenspace s ≠ ⊥ ↔ ∃ j, Ω.mu j = s := by
  constructor
  · intro h
    obtain ⟨e, _, hspan⟩ := Ω.eigenbasis_at hd hs
    by_contra! hn
    have hemp : Set.range e = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (by rintro _ ⟨j, rfl⟩; exact hn j.val j.property)
    rw [hemp, Submodule.span_empty] at hspan
    exact h hspan.symm
  · rintro ⟨j, rfl⟩
    obtain ⟨u, hu, h⟩ := Ω.mu_attained hd j
    have hm : u ∈ Ω.eigenspace (Ω.mu j) := (mem_neumannOperatorEigenspace_iff _ _ _).mpr h
    exact fun he => hu (show u ∈ (⊥ : Submodule ℂ (ComplexNeumann.L2 Ω.domain)) from he ▸ hm)

end HighDimensionalNeumannPolya.LipschitzDomain
