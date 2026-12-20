/-
Adapted from Quanyu Tang and Zuoqin Wang,
polya-neumann-simply-connected-formalization-Palomar-version-v2,
9cc94306a4d35e1cfaca22ae4cd6aab36198fb2a, Apache-2.0.
-/
module

public import HighDimensionalNeumannPolya.ComplexNeumannCount
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! The operator on the range of the shifted form resolvent and its weak equation. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann
open NeumannProduct (Point)
variable {d : ℕ}

theorem resolvent_symmetric (Ω : Opens (Point d)) (f g : L2 Ω) :
    ⟪resolvent Ω f, g⟫_ℂ = ⟪f, resolvent Ω g⟫_ℂ :=
  (resolvent_positive Ω).isSymmetric f g

theorem resolvent_strictPositive (Ω : Opens (Point d)) (f : L2 Ω) (hf : f ≠ 0) :
    0 < (⟪resolvent Ω f, f⟫_ℂ).re := by
  rw [resolvent_inner]
  have ha : valueAdjoint Ω f ≠ 0 := fun h => hf ((valueAdjoint_eq_zero_iff Ω f).mp h)
  exact lt_of_lt_of_eq (sq_pos_of_pos (norm_pos_iff.mpr ha))
    (inner_self_eq_norm_sq (𝕜 := ℂ) (valueAdjoint Ω f)).symm

/-- Shifted resolvent as a partial map with domain all of L². -/
def neumannPartialResolvent (Ω : Opens (Point d)) : L2 Ω →ₗ.[ℂ] L2 Ω :=
  (resolvent Ω).toLinearMap.toPMap ⊤

/-- The inverse shifted operator, before subtracting the identity. -/
def neumannShiftedOperator (Ω : Opens (Point d)) : L2 Ω →ₗ.[ℂ] L2 Ω :=
  (neumannPartialResolvent Ω).inverse

theorem neumannShiftedOperator_domain (Ω : Opens (Point d)) :
    (neumannShiftedOperator Ω).domain = (resolvent Ω).range := by
  rw [neumannShiftedOperator, LinearPMap.inverse_domain]
  ext f
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(v : L2 Ω), hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨⟨v, Submodule.mem_top⟩, hv⟩

def neumannShiftedVector (Ω : Opens (Point d)) (f : L2 Ω) : (neumannShiftedOperator Ω).domain :=
  ⟨resolvent Ω f, by rw [neumannShiftedOperator_domain]; exact ⟨f, rfl⟩⟩

@[simp] theorem neumannShiftedVector_coe (Ω : Opens (Point d)) (f : L2 Ω) :
    (neumannShiftedVector Ω f : L2 Ω) = resolvent Ω f := rfl

theorem neumannShiftedOperator_apply_vector (Ω : Opens (Point d)) (f : L2 Ω) :
    neumannShiftedOperator Ω (neumannShiftedVector Ω f) = f := by
  have hker : (neumannPartialResolvent Ω).ker = ⊥ := by
    rw [LinearPMap.ker_eq_bot']
    intro u hu
    apply Subtype.ext
    exact (resolvent_injective Ω).eq_iff.mp
      (by rw [ZeroMemClass.coe_zero, map_zero]; exact hu)
  exact LinearPMap.inverse_apply_eq hker (x := ⟨f, Submodule.mem_top⟩) rfl

theorem resolvent_shiftedOperator (Ω : Opens (Point d))
    (u : (neumannShiftedOperator Ω).domain) :
    resolvent Ω (neumannShiftedOperator Ω u) = (u : L2 Ω) := by
  obtain ⟨f, hf⟩ : ∃ f, resolvent Ω f = (u : L2 Ω) := by
    have hu : (u : L2 Ω) ∈ (resolvent Ω).range := by
      simpa only [neumannShiftedOperator_domain] using u.property
    exact hu
  have hu : u = neumannShiftedVector Ω f := Subtype.ext hf.symm
  rw [hu, neumannShiftedOperator_apply_vector Ω]
  rfl

theorem neumannShiftedOperator_form_representation (Ω : Opens (Point d))
    (u : Sobolev Ω) (f : L2 Ω) :
    (∃ hu : value Ω u ∈ (neumannShiftedOperator Ω).domain,
      neumannShiftedOperator Ω ⟨value Ω u, hu⟩ = f) ↔
      ∀ v : Sobolev Ω, ⟪v, u⟫_ℂ = ⟪value Ω v, f⟫_ℂ := by
  constructor
  · rintro ⟨hu, huf⟩
    have hJu := resolvent_shiftedOperator Ω ⟨value Ω u, hu⟩
    rw [huf] at hJu
    have huadj : u = valueAdjoint Ω f :=
      value_injective Ω hJu.symm
    intro v
    rw [huadj]
    exact valueAdjoint_inner_right Ω v f
  · intro huf
    have huadj : u = valueAdjoint Ω f := by
      apply ext_inner_left ℂ
      intro v
      exact (huf v).trans (valueAdjoint_inner_right Ω v f).symm
    have hJu : value Ω u = resolvent Ω f := by rw [huadj]; rfl
    have hm : value Ω u ∈ (neumannShiftedOperator Ω).domain := by
      rw [neumannShiftedOperator_domain]
      exact ⟨f, hJu.symm⟩
    refine ⟨hm, ?_⟩
    have hu : (⟨value Ω u, hm⟩ : (neumannShiftedOperator Ω).domain) =
        neumannShiftedVector Ω f := Subtype.ext hJu
    rw [hu]
    exact neumannShiftedOperator_apply_vector Ω f

/-- The Neumann Laplacian itself, obtained by subtracting the shift. -/
def neumannOperator (Ω : Opens (Point d)) : L2 Ω →ₗ.[ℂ] L2 Ω where
  domain := (neumannShiftedOperator Ω).domain
  toFun := (neumannShiftedOperator Ω).toFun - (neumannShiftedOperator Ω).domain.subtype

@[simp] theorem neumannOperator_domain (Ω : Opens (Point d)) :
    (neumannOperator Ω).domain = (resolvent Ω).range :=
  neumannShiftedOperator_domain Ω

@[simp] theorem neumannOperator_apply (Ω : Opens (Point d)) (u : (neumannOperator Ω).domain) :
    neumannOperator Ω u = neumannShiftedOperator Ω u - (u : L2 Ω) := rfl

theorem neumannOperator_dense_domain (Ω : Opens (Point d)) :
    Dense ((neumannOperator Ω).domain : Set (L2 Ω)) := by
  rw [neumannOperator_domain]
  exact resolvent_denseRange Ω

/-- Representation by the actual gradient form, with no spectral assumptions. -/
theorem neumannOperator_form_representation (Ω : Opens (Point d))
    (u : Sobolev Ω) (f : L2 Ω) :
    (∃ hu : value Ω u ∈ (neumannOperator Ω).domain,
      neumannOperator Ω ⟨value Ω u, hu⟩ = f) ↔
      ∀ v : Sobolev Ω,
        energy v u = ⟪value Ω v, f⟫_ℂ := by
  have hshift := neumannShiftedOperator_form_representation Ω u (f + value Ω u)
  have hl : (∃ hu : value Ω u ∈ (neumannOperator Ω).domain,
      neumannOperator Ω ⟨value Ω u, hu⟩ = f) ↔
      (∃ hu : value Ω u ∈ (neumannShiftedOperator Ω).domain,
        neumannShiftedOperator Ω ⟨value Ω u, hu⟩ = f + value Ω u) := by
    change (∃ hu : value Ω u ∈ (neumannShiftedOperator Ω).domain,
      neumannShiftedOperator Ω ⟨value Ω u, hu⟩ - value Ω u = f) ↔ _
    simp only [sub_eq_iff_eq_add]
  rw [hl, hshift]
  apply forall_congr'
  intro v
  rw [sobolev_inner, inner_add_right, add_comm (inner ℂ (value Ω v) f)]
  change mass v u + energy v u = mass v u + ⟪value Ω v, f⟫_ℂ ↔ _
  exact add_left_cancel_iff

theorem operator_form_witness (Ω : Opens (Point d)) (u : (neumannOperator Ω).domain) :
    ∃ v : Sobolev Ω, value Ω v = (u : L2 Ω) ∧
      ∀ w : Sobolev Ω, energy w v = ⟪value Ω w, neumannOperator Ω u⟫_ℂ := by
  let v := valueAdjoint Ω (neumannShiftedOperator Ω u)
  have hv : value Ω v = (u : L2 Ω) := resolvent_shiftedOperator Ω u
  refine ⟨v, hv, (neumannOperator_form_representation Ω v _).mp ?_⟩
  rw [hv]
  exact ⟨u.property, rfl⟩

theorem neumannOperator_nonneg (Ω : Opens (Point d)) (u : (neumannOperator Ω).domain) :
    0 ≤ (⟪(u : L2 Ω), neumannOperator Ω u⟫_ℂ).re := by
  obtain ⟨v, hv, hw⟩ := operator_form_witness Ω u
  rw [← hv, ← hw]
  exact inner_self_nonneg (𝕜 := ℂ) (x := gradient Ω v)

/-- Operator eigenvectors, viewed in the ambient L² space. -/
def neumannOperatorEigenspace (Ω : Opens (Point d)) (E : ℝ) : Submodule ℂ (L2 Ω) :=
  ((neumannOperator Ω).toFun - (E : ℂ) • (neumannOperator Ω).domain.subtype).ker.map
    (neumannOperator Ω).domain.subtype

theorem mem_neumannOperatorEigenspace_iff (Ω : Opens (Point d)) (E : ℝ) (u : L2 Ω) :
    u ∈ neumannOperatorEigenspace Ω E ↔
      ∃ hu : u ∈ (neumannOperator Ω).domain,
        neumannOperator Ω ⟨u, hu⟩ = (E : ℂ) • u := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v.property, ?_⟩
    have h := LinearMap.mem_ker.mp hv
    change neumannOperator Ω v - (E : ℂ) • (v : L2 Ω) = 0 at h
    exact sub_eq_zero.mp h
  · rintro ⟨hu, hAu⟩
    refine ⟨⟨u, hu⟩, ?_, rfl⟩
    apply LinearMap.mem_ker.mpr
    change neumannOperator Ω ⟨u, hu⟩ - (E : ℂ) • u = 0
    exact sub_eq_zero.mpr hAu

theorem neumannShiftedOperator_symmetric (Ω : Opens (Point d))
    (u v : (neumannShiftedOperator Ω).domain) :
    ⟪neumannShiftedOperator Ω u, (v : L2 Ω)⟫_ℂ =
      ⟪(u : L2 Ω), neumannShiftedOperator Ω v⟫_ℂ := by
  calc
    ⟪neumannShiftedOperator Ω u, (v : L2 Ω)⟫_ℂ =
        ⟪neumannShiftedOperator Ω u, resolvent Ω (neumannShiftedOperator Ω v)⟫_ℂ := by
      rw [resolvent_shiftedOperator Ω]
    _ = ⟪resolvent Ω (neumannShiftedOperator Ω u), neumannShiftedOperator Ω v⟫_ℂ :=
      (resolvent_symmetric Ω _ _).symm
    _ = _ := by rw [resolvent_shiftedOperator Ω]

theorem neumannOperator_formalAdjoint (Ω : Opens (Point d)) :
    (neumannOperator Ω).IsFormalAdjoint (neumannOperator Ω) := by
  intro u v
  simp only [neumannOperator_apply, inner_sub_left, inner_sub_right]
  exact congrArg (· - _) (neumannShiftedOperator_symmetric Ω u v)

def neumannOperatorVector (Ω : Opens (Point d)) (f : L2 Ω) : (neumannOperator Ω).domain :=
  neumannShiftedVector Ω f

@[simp] theorem neumannOperatorVector_coe (Ω : Opens (Point d)) (f : L2 Ω) :
    (neumannOperatorVector Ω f : L2 Ω) = resolvent Ω f := rfl

theorem neumannOperator_apply_vector (Ω : Opens (Point d)) (f : L2 Ω) :
    neumannOperator Ω (neumannOperatorVector Ω f) = f - resolvent Ω f := by
  rw [neumannOperator_apply]
  exact congrArg (fun x => x - resolvent Ω f)
    (neumannShiftedOperator_apply_vector Ω f)

/-- One direction of the resolvent identity, on the genuine operator domain. -/
theorem resolvent_operator (Ω : Opens (Point d))
    (u : (neumannOperator Ω).domain) :
    resolvent Ω (neumannOperator Ω u + (u : L2 Ω)) = (u : L2 Ω) := by
  rw [neumannOperator_apply, sub_add_cancel]
  exact resolvent_shiftedOperator Ω u

theorem resolvent_adjointOperator (Ω : Opens (Point d))
    (u : (neumannOperator Ω).adjoint.domain) :
    resolvent Ω ((neumannOperator Ω).adjoint u + (u : L2 Ω)) = (u : L2 Ω) := by
  apply ext_inner_right ℂ
  intro f
  rw [resolvent_symmetric, inner_add_left]
  have h := LinearPMap.adjoint_isFormalAdjoint
    (hT := neumannOperator_dense_domain Ω) u (neumannOperatorVector Ω f)
  change ⟪(neumannOperator Ω).adjoint u, resolvent Ω f⟫_ℂ =
    ⟪(u : L2 Ω), neumannOperator Ω (neumannOperatorVector Ω f)⟫_ℂ at h
  rw [h, neumannOperator_apply_vector Ω, inner_sub_right]
  exact sub_add_cancel _ _

/-- Self-adjointness of the Neumann Laplacian via its shifted resolvent. -/
theorem neumannOperator_selfAdjoint (Ω : Opens (Point d)) :
    IsSelfAdjoint (neumannOperator Ω) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro f hf
      rw [neumannOperator_domain]
      exact ⟨(neumannOperator Ω).adjoint ⟨f, hf⟩ + f,
        resolvent_adjointOperator Ω ⟨f, hf⟩⟩
    · intro u v huv
      have hsum : (neumannOperator Ω).adjoint u + (u : L2 Ω) =
          neumannOperator Ω v + (v : L2 Ω) := by
        apply resolvent_injective Ω
        rw [resolvent_adjointOperator Ω, resolvent_operator Ω]
        exact huv
      rw [huv] at hsum
      exact add_right_cancel hsum
  · exact LinearPMap.IsFormalAdjoint.le_adjoint
      (hT := neumannOperator_dense_domain Ω) (neumannOperator_formalAdjoint Ω)

theorem neumannOperator_closed (Ω : Opens (Point d)) :
    (neumannOperator Ω).IsClosed := (neumannOperator_selfAdjoint Ω).isClosed

/-- The inverse spectral parameter is proved from both resolvent identities. -/
theorem neumannOperator_eigen_iff_resolvent (Ω : Opens (Point d))
    (c : ℂ) (hc : c + 1 ≠ 0) (u : L2 Ω) :
    (∃ hu : u ∈ (neumannOperator Ω).domain,
      neumannOperator Ω ⟨u, hu⟩ = c • u) ↔
      resolvent Ω u = (c + 1)⁻¹ • u := by
  constructor
  · rintro ⟨hu, hAu⟩
    have h := resolvent_operator Ω ⟨u, hu⟩
    have heq : c • u + u = (c + 1) • u := by rw [add_smul, one_smul]
    rw [hAu, heq, map_smul] at h
    calc
      resolvent Ω u = (c + 1)⁻¹ • ((c + 1) • resolvent Ω u) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = (c + 1)⁻¹ • u := congrArg ((c + 1)⁻¹ • ·) h
  · intro hK
    have hKu : resolvent Ω ((c + 1) • u) = u := by
      rw [map_smul, hK, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hm : u ∈ (neumannOperator Ω).domain := by
      rw [neumannOperator_domain]
      exact ⟨(c + 1) • u, hKu⟩
    refine ⟨hm, ?_⟩
    have huv : (⟨u, hm⟩ : (neumannOperator Ω).domain) =
        neumannOperatorVector Ω ((c + 1) • u) := Subtype.ext hKu.symm
    rw [huv, neumannOperator_apply_vector Ω, hKu, add_smul, one_smul, add_sub_cancel_right]

theorem neumannOperatorEigenspace_eq_resolvent (Ω : Opens (Point d))
    (E : ℝ) (hE : E + 1 ≠ 0) :
    neumannOperatorEigenspace Ω E =
      Module.End.eigenspace (resolvent Ω).toLinearMap ((E + 1 : ℝ)⁻¹ : ℂ) := by
  ext u
  rw [mem_neumannOperatorEigenspace_iff,
    neumannOperator_eigen_iff_resolvent Ω (E : ℂ) (by exact_mod_cast hE),
    Module.End.mem_eigenspace_iff]
  norm_cast

end HighDimensionalNeumannPolya.ComplexNeumann
