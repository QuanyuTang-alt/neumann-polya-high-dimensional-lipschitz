module

public import HighDimensionalNeumannPolya.ComplexSobolev
public import HighDimensionalNeumannPolya.AdjointIndex

/-!
The shifted Neumann form resolvent and strict spectral count on the actual
complex Sobolev graph. Equality with the complex variational form index is
proved for every positive energy, without compact resolvent or boundary
regularity assumptions.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def valueAdjoint (Ω : Opens (Point d)) : L2 Ω →L[ℂ] Sobolev Ω :=
  ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Sobolev Ω) (F := L2 Ω) (value Ω)

theorem valueAdjoint_inner_right (Ω : Opens (Point d)) (u : Sobolev Ω) (f : L2 Ω) :
    ⟪u, valueAdjoint Ω f⟫_ℂ = ⟪value Ω u, f⟫_ℂ := by
  rw [valueAdjoint, ContinuousLinearMap.adjoint_inner_right]

/-- The genuine inverse of the shifted weak Neumann form. -/
def resolvent (Ω : Opens (Point d)) : L2 Ω →L[ℂ] L2 Ω :=
  (value Ω).comp (valueAdjoint Ω)

theorem resolvent_inner (Ω : Opens (Point d)) (f g : L2 Ω) :
    ⟪resolvent Ω f, g⟫_ℂ = ⟪valueAdjoint Ω f, valueAdjoint Ω g⟫_ℂ :=
  (valueAdjoint_inner_right Ω _ _).symm

theorem resolvent_positive (Ω : Opens (Point d)) : (resolvent Ω).IsPositive := by
  constructor
  · intro f g
    change ⟪resolvent Ω f, g⟫_ℂ = ⟪f, resolvent Ω g⟫_ℂ
    rw [resolvent_inner, ← inner_conj_symm f (resolvent Ω g), resolvent_inner,
      inner_conj_symm]
  · intro f
    change 0 ≤ (⟪resolvent Ω f, f⟫_ℂ).re
    rw [resolvent_inner]
    exact inner_self_nonneg (𝕜 := ℂ) (x := valueAdjoint Ω f)

theorem resolvent_selfAdjoint (Ω : Opens (Point d)) : IsSelfAdjoint (resolvent Ω) :=
  (resolvent_positive Ω).isSelfAdjoint

theorem valueAdjoint_eq_zero_iff (Ω : Opens (Point d)) (f : L2 Ω) :
    valueAdjoint Ω f = 0 ↔ f = 0 := by
  constructor
  · intro hf
    have hker : (valueAdjoint Ω).ker = ⊥ := by
      have hd := denseRange_value Ω
      change Dense ((value Ω).range : Set (L2 Ω)) at hd
      rw [Submodule.dense_iff_topologicalClosure_eq_top,
        Submodule.topologicalClosure_eq_top_iff] at hd
      rw [ContinuousLinearMap.orthogonal_range (𝕜 := ℂ)
        (E := Sobolev Ω) (F := L2 Ω) (value Ω)] at hd
      exact hd
    have hm : f ∈ (valueAdjoint Ω).ker := hf
    rw [hker] at hm
    exact hm
  · rintro rfl
    exact map_zero _

theorem resolvent_injective (Ω : Opens (Point d)) : Function.Injective (resolvent Ω) := by
  change Function.Injective (resolvent Ω).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  change resolvent Ω f = 0 at hf
  have ha : valueAdjoint Ω f = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← resolvent_inner Ω f f, hf, inner_zero_left]
  exact (valueAdjoint_eq_zero_iff Ω f).mp ha

theorem resolvent_denseRange (Ω : Opens (Point d)) : DenseRange (resolvent Ω) := by
  change Dense ((resolvent Ω).range : Set (L2 Ω))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range]
  rw [(resolvent_positive Ω).isSymmetric.clm_adjoint_eq]
  exact LinearMap.ker_eq_bot.mpr (resolvent_injective Ω)

theorem resolvent_form_representation (Ω : Opens (Point d)) (u : Sobolev Ω) (f : L2 Ω) :
    u = valueAdjoint Ω f ↔
      ∀ v : Sobolev Ω, mass v u + energy v u = ⟪value Ω v, f⟫_ℂ := by
  simp_rw [← sobolev_inner]
  constructor
  · rintro rfl v
    exact valueAdjoint_inner_right Ω v f
  · intro h
    apply ext_inner_left ℂ
    intro v
    exact (h v).trans (valueAdjoint_inner_right Ω v f).symm

theorem norm_value_le_one (Ω : Opens (Point d)) : ‖value Ω‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  rw [one_mul]
  change ‖u.val.fst‖ ≤ ‖u.val‖
  exact WithLp.norm_fst_le (L2 Ω) u.val

theorem norm_resolvent_le_one (Ω : Opens (Point d)) : ‖resolvent Ω‖ ≤ 1 := by
  have ha : ‖valueAdjoint Ω‖ = ‖value Ω‖ := by
    unfold valueAdjoint
    exact LinearIsometryEquiv.norm_map _ _
  have hc := (value Ω).opNorm_comp_le (valueAdjoint Ω)
  rw [← resolvent, ha] at hc
  exact hc.trans (by
    have h := norm_value_le_one Ω
    nlinarith only [h, norm_nonneg (value Ω)])

/-- The complex Neumann form at energy `E`. -/
def positiveForm {Ω : Opens (Point d)} (E : ℝ) (u : Sobolev Ω) : ℝ :=
  E * (mass u u).re - (energy u u).re

def IsPositiveSubspace {Ω : Opens (Point d)} (E : ℝ)
    (S : Submodule ℂ (Sobolev Ω)) : Prop :=
  ∀ u : S, u ≠ 0 → 0 < positiveForm E (u : Sobolev Ω)

def formIndex (Ω : Opens (Point d)) (E : ℝ) : ℕ∞ :=
  sSup {n | ∃ S : Submodule ℂ (Sobolev Ω), FiniteDimensional ℂ S ∧
    n = (Module.finrank ℂ S : ℕ∞) ∧ IsPositiveSubspace E S}

theorem shiftedGram_eq_positiveForm (Ω : Opens (Point d)) (E : ℝ) (u : Sobolev Ω) :
    (⟪u, shiftedGram (value Ω) (E + 1) u⟫_ℂ).re = positiveForm E u := by
  rw [shiftedGram_inner]
  have hs : ‖u‖ ^ 2 = (mass u u).re + (energy u u).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sobolev_inner]
    exact Complex.add_re _ _
  have hm : (mass u u).re = ‖value Ω u‖ ^ 2 := by
    change RCLike.re (inner ℂ (value Ω u) (value Ω u)) = _
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hs, ← hm, positiveForm]
  ring

theorem formIndex_eq_shiftedGram_index (Ω : Opens (Point d)) (E : ℝ) :
    formIndex Ω E = operatorPositiveIndex
      (shiftedGram (H := Sobolev Ω) (K := L2 Ω) (value Ω) (E + 1)) := by
  simp only [formIndex, operatorPositiveIndex, IsPositiveSubspace,
    IsOperatorPositiveSubspace, shiftedGram_eq_positiveForm]

/-- The strict subspace of the shifted Neumann resolvent, above
`1 / (E + 1)`. This is a closed subspace even without compact resolvent. -/
def spectralSubspace (Ω : Opens (Point d)) (E : ℝ) : Submodule ℂ (L2 Ω) :=
  positiveSpectralSubspace
    (shiftedGram (H := L2 Ω) (K := Sobolev Ω) (valueAdjoint Ω) (E + 1))

/-- Extended dimension of the strict Neumann spectral subspace. -/
def count (Ω : Opens (Point d)) (E : ℝ) : ℕ∞ :=
  extendedDimension (spectralSubspace Ω E)

theorem shiftedGram_adjoint_eq_resolvent (Ω : Opens (Point d)) (E : ℝ) :
    shiftedGram (H := L2 Ω) (K := Sobolev Ω) (valueAdjoint Ω) (E + 1) =
      ((E + 1 : ℝ) : ℂ) • resolvent Ω - ContinuousLinearMap.id ℂ (L2 Ω) := by
  simp only [shiftedGram, valueAdjoint, ContinuousLinearMap.adjoint_adjoint, resolvent]

theorem shiftedResolvent_selfAdjoint (Ω : Opens (Point d)) (E : ℝ) :
    IsSelfAdjoint
      (shiftedGram (H := L2 Ω) (K := Sobolev Ω) (valueAdjoint Ω) (E + 1)) := by
  rw [shiftedGram_adjoint_eq_resolvent]
  have hq : IsSelfAdjoint ((E + 1 : ℝ) : ℂ) := by simp [isSelfAdjoint_iff]
  exact (hq.smul (resolvent_selfAdjoint Ω)).sub (IsSelfAdjoint.one (L2 Ω →L[ℂ] L2 Ω))

/-- Exact equivalence of the strict resolvent count and the complex
Neumann form index on every Euclidean open set. -/
theorem count_eq_formIndex (Ω : Opens (Point d)) {E : ℝ} (hE : 0 < E) :
    count Ω E = formIndex Ω E := by
  rw [formIndex_eq_shiftedGram_index,
    shiftedGram_index_eq_adjoint (H := Sobolev Ω) (K := L2 Ω) (value Ω) (by linarith)]
  exact (operatorPositiveIndex_eq_spectral_dimension
    (shiftedGram (H := L2 Ω) (K := Sobolev Ω) (valueAdjoint Ω) (E + 1))
    (shiftedResolvent_selfAdjoint Ω E)).symm

end HighDimensionalNeumannPolya.ComplexNeumann
