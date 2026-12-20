module

public import HighDimensionalNeumannPolya.CoordinateExchange

/-! Replacing a coordinate by a fresh independent draw with its own
density preserves the product law. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

theorem invariant_density {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {T : P → P} (ht : MeasurePreserving T μ μ) {w : P → ℝ≥0∞}
    (hm : Measurable w) (he : ∀ x, w (T x) = w x) :
    MeasurePreserving T (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨ht.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply ht.measurable hs,withDensity_apply _ (ht.measurable hs),
    withDensity_apply _ hs,← lintegral_indicator (ht.measurable hs),← lintegral_indicator hs]
  have h := lintegral_map (hm.indicator hs) ht.measurable (μ := μ)
  rw [ht.map_eq] at h
  refine Eq.trans ?_ h.symm
  apply lintegral_congr
  intro x
  by_cases hs : T x ∈ s
  · rw [Set.indicator_of_mem (show x ∈ T ⁻¹' s from hs),Set.indicator_of_mem hs,he]
  · rw [Set.indicator_of_notMem (show x ∉ T ⁻¹' s from hs),Set.indicator_of_notMem hs]

variable {d : ℕ} {w : Fin d → ℝ}

theorem exchange_density (w : Fin d → ℝ) (i : Fin d) (r : Point d) (s : ℝ) :
    frozenProductDensity w (replaceCoordinate i r s) * frozenDensity (w i) 0 (r i) =
      frozenProductDensity w r * frozenDensity (w i) 0 s := by
  let I := Finset.univ.erase i
  have he : (∏ j ∈ I, frozenDensity (w j) 0 (replaceCoordinate i r s j)) =
      ∏ j ∈ I, frozenDensity (w j) 0 (r j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [replaceCoordinate_ne (Finset.mem_erase.mp hj).1]
  unfold frozenProductDensity
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => frozenDensity (w j) 0 (r j))
      (Finset.mem_univ i),he,replaceCoordinate_eq]
  ring

theorem resample_preserving (hw : ∀ j, 0 < w j) (i : Fin d) :
    MeasurePreserving (fun p : Point d × ℝ => replaceCoordinate i p.1 p.2)
      ((frozenProductLaw w).prod (densityLaw (frozenDensity (w i) 0))) (frozenProductLaw w) := by
  let := frozenDensity_probability (hw i) 0
  let m := (frozenProductLaw w).prod (densityLaw (frozenDensity (w i) 0))
  have h : MeasurePreserving (fun p : Point d × ℝ => (replaceCoordinate i p.1 p.2,p.1 i))
      m m := by
    unfold m frozenProductLaw densityLaw
    rw [prod_withDensity (frozenProduct_smooth _).continuous.measurable.ennreal_ofReal
      (frozenDensity_smooth _ _).continuous.measurable.ennreal_ofReal]
    refine invariant_density (exchangeCoordinate_volume i) ?_ ?_
    · exact (((frozenProduct_smooth w).continuous.measurable.comp measurable_fst).ennreal_ofReal).mul
        (((frozenDensity_smooth _ _).continuous.measurable.comp measurable_snd).ennreal_ofReal)
    · intro p
      dsimp only
      rw [← ENNReal.ofReal_mul (frozenProduct_nonneg hw _),
        ← ENNReal.ofReal_mul (frozenProduct_nonneg hw _),exchange_density]
  exact measurePreserving_fst.comp h

theorem resample_integral (hw : ∀ j, 0 < w j) (i : Fin d) {f : Point d → ℝ}
    (hf : Integrable f (frozenProductLaw w)) :
    (∫ r, f r ∂frozenProductLaw w) =
      ∫ r, ∫ s, f (replaceCoordinate i r s) ∂densityLaw (frozenDensity (w i) 0)
        ∂frozenProductLaw w := by
  let := frozenDensity_probability (hw i) 0
  let := frozenProduct_probability hw
  have h := resample_preserving hw i
  have he := integral_map h.measurable.aemeasurable
    (h.map_eq.symm ▸ hf.aestronglyMeasurable : AEStronglyMeasurable f _)
  rw [h.map_eq] at he
  exact he.trans (integral_prod _ (h.integrable_comp_of_integrable hf))

end HighDimensionalNeumannPolya
