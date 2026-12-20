module

public import HighDimensionalNeumannPolya.FrozenProductLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Simultaneous almost-everywhere coverage for every nonzero interaction
entry in a finite box. One large component of the displacement suffices. -/

@[expose] public noncomputable section
open Set MeasureTheory Filter NormedSpace
namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι] {c : ℝ} {y z a : EuclideanSpace ℝ ι}

theorem separated_parameter_ae (hι : 2 ≤ Fintype.card ι)
    (hyz : y ≠ z) : ∀ᵐ a : EuclideanSpace ℝ ι, y + a ∉ ℝ ∙ (y-z) := by
  let S := ℝ ∙ (y-z)
  have hne : S ≠ ⊤ := by
    have hs : Module.finrank ℝ S = 1 := finrank_span_singleton (sub_ne_zero.mpr hyz)
    intro he
    rw [he, finrank_top, finrank_euclideanSpace] at hs
    omega
  have hm : volume (S : Set (EuclideanSpace ℝ ι)) = 0 := Measure.addHaar_submodule volume S hne
  rw [ae_iff]
  simp only [not_not]
  change volume ((fun a => y+a) ⁻¹' (S : Set (EuclideanSpace ℝ ι))) = 0
  rw [measure_preimage_add, hm]

theorem GridSelection.of_off_line (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1/20000)
    (i : ι) (hw : (y-z) i ≠ 0) (ha : y+a ∉ ℝ ∙ (y-z)) :
    ∃ n m k, GridSelection c n m k y z a := by
  have hy : y+a ≠ 0 := by
    intro he
    exact ha (he.symm ▸ (Submodule.zero_mem (ℝ ∙ (y-z))))
  have hz : z+a ≠ 0 := by
    intro he
    apply ha
    rw [show y+a = y-z by rw [eq_neg_of_add_eq_zero_right he]; abel]
    exact Submodule.mem_span_singleton_self _
  have hs : 0 < projectiveDirectionSeparation (normalize (y+a)) (normalize (z+a)) := by
    by_contra! hn
    obtain ⟨t, _, ht⟩ := projective_parameter_tube i (abs_pos.mpr hw) le_rfl
      (le_refl ‖y+a‖) (le_refl ‖y-z‖) hn
    rw [mul_zero, mul_zero, zero_div] at ht
    have ht := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ht (norm_nonneg _)))
    apply ha
    rw [ht, ← add_assoc, add_neg_cancel, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨n,m,k,h₁,h₂,h₃,_⟩ := exists_selectedDyadicRectangle hc hsmall y z a hy hz hs
  exact ⟨n,m,k,h₁,h₂,h₃⟩

theorem grid_selection_ae (hι : 2 ≤ Fintype.card ι) (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1/20000)
    (i : ι) (hw : (y-z) i ≠ 0) :
    ∀ᵐ a : EuclideanSpace ℝ ι, ∃! s : ℕ × ℕ × ℕ, GridSelection c s.1 s.2.1 s.2.2 y z a := by
  have hne : y ≠ z := by
    rintro rfl
    simp at hw
  filter_upwards [separated_parameter_ae hι hne] with a ha
  obtain ⟨n,m,k,h⟩ := GridSelection.of_off_line hc hsmall i hw ha
  refine ⟨(n,m,k), h, ?_⟩
  rintro ⟨n',m',k'⟩ h'
  obtain ⟨hn,hm,hk⟩ := h'.levels_unique h
  exact Prod.ext hn (Prod.ext hm hk)

theorem grid_interaction_ae {A B : Type*} [Countable A] [Countable B]
    (hι : 2 ≤ Fintype.card ι) (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1/20000) (i : ι)
    (Y : A → EuclideanSpace ℝ ι) (Z : B → EuclideanSpace ℝ ι) (E : A → B → ℂ)
    (hgap : ∀ j k, E j k ≠ 0 → (Y j-Z k) i ≠ 0) (δ : ι → ℝ) :
    ∀ᵐ a ∂frozenProductLaw δ, ∀ j k, E j k ≠ 0 →
      ∃! s : ℕ × ℕ × ℕ, GridSelection c s.1 s.2.1 s.2.2 (Y j) (Z k) a := by
  have hh : ∀ᵐ a : EuclideanSpace ℝ ι, ∀ j k, E j k ≠ 0 →
      ∃! s : ℕ × ℕ × ℕ, GridSelection c s.1 s.2.1 s.2.2 (Y j) (Z k) a := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
    by_cases he : E j k = 0
    · exact Eventually.of_forall fun _ h => (h he).elim
    exact (grid_selection_ae hι hc hsmall i (hgap j k he)).mono fun _ h _ => h
  exact (withDensity_absolutelyContinuous _ _).ae_le hh

end HighDimensionalNeumannPolya
