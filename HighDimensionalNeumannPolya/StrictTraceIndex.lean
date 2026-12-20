module

public import HighDimensionalNeumannPolya.TraceDistribution
public import HighDimensionalNeumannPolya.TraceDiagonalExpansion
public import HighDimensionalNeumannPolya.PositiveSpectralSubspace

/-! The strict upper tail of a localized spectral measure equals the
variational index, with the full eigenspace at the threshold excluded. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace ENNReal

namespace HighDimensionalNeumannPolya.TraceEigenbasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →L[ℂ] H} (e : TraceEigenbasis A) {δ l : ℝ}

theorem hasSum_shift (hA : IsSelfAdjoint A) (l : ℝ) (x : H) :
    HasSum (fun i => (e.val i - l) * ‖⟪e.b i,x⟫_ℂ‖ ^ 2)
      (realDiagonal (A - (l : ℂ) • 1) x) := by
  have hs : IsSelfAdjoint (A - (l : ℂ) • 1) :=
    hA.sub (by simp [isSelfAdjoint_iff])
  refine hasSum_realDiagonal_eigen e.b _ hs.isSymmetric _ ?_ x
  intro i
  simp only [sub_apply, e.eigen, smul_apply, one_apply_eq_self,
    Complex.ofReal_sub, sub_smul]

theorem strict_card_index (hA : IsSelfAdjoint A)
    (s : Finset e.ι) (hs : ∀ i, i ∈ s ↔ l < e.val i) :
    operatorPositiveIndex (A - (l : ℂ) • 1) = (s.card : ℕ∞) := by
  classical
  let v : s → H := fun i => e.b i.val
  have hv : Orthonormal ℂ v := e.b.orthonormal.comp _ Subtype.val_injective
  let S := Submodule.span ℂ (range v)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (finite_range v)
  have hdim : Module.finrank ℂ S = s.card := by
    rw [show S = _ from rfl, finrank_span_eq_card hv.linearIndependent, Fintype.card_coe]
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨T, hT, rfl, hp⟩
    let : FiniteDimensional ℂ T := hT
    have hinj : Function.Injective (S.orthogonalProjectionOnto.domRestrict T) := by
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro u hu
      by_contra hn
      have ho : (u : H) ∈ Sᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hu
      have he := e.hasSum_shift hA l (u : H)
      apply (hp u hn).not_ge
      change realDiagonal _ _ ≤ 0
      rw [← he.tsum_eq]
      apply tsum_nonpos
      intro i
      by_cases hi : i ∈ s
      · have hz : ⟪e.b i,(u : H)⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal S _).mp ho (v ⟨i,hi⟩)
            (Submodule.subset_span (mem_range_self _))
        simp [hz]
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (le_of_not_gt (mt (hs i).mpr hi))) (sq_nonneg _)
    rw [← hdim]
    exact ENat.natCast_le_natCast.mpr (LinearMap.finrank_le_finrank_of_injective
      (show Function.Injective (S.orthogonalProjectionOnto.domRestrict T).toLinearMap from hinj))
  · refine le_sSup ⟨S, inferInstance, by rw [hdim], ?_⟩
    intro u hu
    have hlow (i : e.ι) (hi : i ∉ s) : ⟪e.b i,(u : H)⟫_ℂ = 0 := by
      have hle : S ≤ (ℂ ∙ e.b i)ᗮ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        exact e.b.orthonormal.inner_eq_zero (show i ≠ j.val from
          fun h => hi (h.symm ▸ j.property))
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle u.property)
    have hex : ∃ i, ⟪e.b i,(u : H)⟫_ℂ ≠ 0 := by
      by_contra! h
      apply hu
      apply Subtype.ext
      apply e.b.repr.injective
      ext i
      simp [HilbertBasis.repr_apply_apply, h]
    obtain ⟨i,hi⟩ := hex
    have hmem : i ∈ s := by_contra fun h => hi (hlow i h)
    have he := e.hasSum_shift hA l (u : H)
    change 0 < realDiagonal _ _
    rw [← he.tsum_eq]
    refine he.summable.tsum_pos (fun j => ?_) i
      (mul_pos (sub_pos.mpr ((hs i).mp hmem)) (sq_pos_of_pos (norm_pos_iff.mpr hi)))
    by_cases hj : j ∈ s
    · exact mul_nonneg (sub_nonneg.mpr ((hs j).mp hj).le) (sq_nonneg _)
    · simp [hlow j hj]

theorem strict_highMeasure (hc : IsTraceClass A) (hA : IsSelfAdjoint A)
    (hδ : 0 < δ) (hl : δ ≤ l) :
    ∃ n : ℕ, operatorPositiveIndex (A - (l : ℂ) • 1) = (n : ℕ∞) ∧
      (e.highMeasure hc hδ).real (Ioi l) = n := by
  classical
  let t := (e.finite_above hc hδ).toFinset
  let s := t.filter (fun i => l < e.val i)
  have hs (i : e.ι) : i ∈ s ↔ l < e.val i := by
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hi => ⟨(e.finite_above hc hδ).mem_toFinset.mpr (hl.trans hi.le), hi⟩⟩
  refine ⟨s.card, e.strict_card_index hA s hs, ?_⟩
  rw [← setIntegral_one_eq_measureReal, ← integral_indicator measurableSet_Ioi,
    e.integral_highMeasure]
  simp [Set.indicator, s, t]

end HighDimensionalNeumannPolya.TraceEigenbasis
