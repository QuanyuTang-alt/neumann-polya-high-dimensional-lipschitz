module

public import HighDimensionalNeumannPolya.SourceWordFiniteReconstruction

/-!
The complete original-order source-word defect has an exponential
angular bound. The actual finite layer decomposition is summed, and
the resulting constant is independent of the chosen layer cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def finiteLayerCubeBudget (c : ℝ) (k : ℕ) : ℝ :=
  (1 - Real.exp (-(c / ((k : ℝ) + 1))))⁻¹ ^ k

theorem finiteLayerCubeBudget_nonneg {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 ≤ finiteLayerCubeBudget c k := by
  unfold finiteLayerCubeBudget
  have h : Real.exp (-(c / ((k : ℝ) + 1))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hc (by positivity)))
  exact pow_nonneg (inv_nonneg.mpr (by linarith)) _

theorem finiteLayerCubeBudget_mono {c : ℝ} (hc : 0 < c) {k L : ℕ} (hkl : k ≤ L) :
    finiteLayerCubeBudget c k ≤ finiteLayerCubeBudget c L := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hL : 0 < (L : ℝ) + 1 := by positivity
  have hkl' : (k : ℝ) + 1 ≤ (L : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkl 1
  have hquot : c / ((L : ℝ) + 1) ≤ c / ((k : ℝ) + 1) :=
    div_le_div_of_nonneg_left hc.le hk hkl'
  have hdenL : 0 < 1 - Real.exp (-(c / ((L : ℝ) + 1))) := by
    have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hc hL))
    linarith only [h]
  have hden : 1 - Real.exp (-(c / ((L : ℝ) + 1))) ≤
      1 - Real.exp (-(c / ((k : ℝ) + 1))) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hquot)) 1
  have hinv : (1 - Real.exp (-(c / ((k : ℝ) + 1))))⁻¹ ≤
      (1 - Real.exp (-(c / ((L : ℝ) + 1))))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hdenL hden
  have hbase : 1 ≤ (1 - Real.exp (-(c / ((L : ℝ) + 1))))⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hdenL).mpr
    have h := (Real.exp_pos (-(c / ((L : ℝ) + 1)))).le
    linarith only [h]
  unfold finiteLayerCubeBudget
  exact (pow_le_pow_left₀ (inv_nonneg.mpr (hdenL.le.trans hden)) hinv k).trans
    (pow_le_pow_right₀ hbase hkl)

theorem sourceWordMultiplierCount_le_length {ε : ℝ≥0} {t : ℝ} {d : ℕ}
    (us : List (SourceWordPathFactor ε t d)) :
    sourceWordMultiplierCount us ≤ us.length := by
  induction us with
  | nil => exact le_rfl
  | cons u us ih =>
    cases u <;> simp only [sourceWordMultiplierCount, List.length_cons] <;> omega

theorem uniform_source_original_word_exponential (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N L : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ us : List (SourceWordPathFactor ε t d), us.length ≤ L →
            sourceWordLayerDegree us ≤ N →
              (∀ a, SourceWordPathFactor.multiplier a ∈ us → a.factor.bound ≤ C) →
                SourceWordPathFactor.projection ∈ us → ∀ j : ℕ, ∀ s : Finset (Fin d),
                  (∃ a, SourceWordPathFactor.multiplier a ∈ us ∧
                    ComplexPhysicalBandSupported s a.factor.value ∧ j ≤ s.card) →
                      IsHilbertSchmidt (sourceOriginalRightDefect Ω us) ∧
                        hilbertSchmidtNorm (sourceOriginalRightDefect Ω us) ≤
                          Q * Real.exp (-sourceLayerWordRate ε * (j : ℝ)) *
                            Real.sqrt (sourceProjectionHeatBudget Ω hfinite) := by
  obtain ⟨Q, hQ, D, hD⟩ := uniform_source_layer_original_paths ε hT hC N L
  let c := sourceLayerWordRate ε
  have hc : 0 < c := sourceLayerWordRate_pos ε
  refine ⟨Q * finiteLayerCubeBudget c L,
    mul_nonneg hQ (finiteLayerCubeBudget_nonneg hc L), D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT us hlen hdegree hb hp j s hang
  obtain ⟨K, hK⟩ := exists_uniform_finite_source_layer_cutoff ε t d
  let A := fun ns : Fin (sourceWordMultiplierCount us) → Fin (K + 1) =>
    sourceLayerRightDefect Ω (sourceWordLayers K us ns)
  have hA : ∀ ns, IsHilbertSchmidt (A ns) ∧
      hilbertSchmidtNorm (A ns) ≤ Q *
        Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (j : ℝ))) *
          Real.sqrt (sourceProjectionHeatBudget Ω hfinite) := by
    intro ns
    have h := hD d hd Ω hfinite hpos t ht htT (sourceWordLayers K us ns)
      (by simpa only [sourceWordLayers_length] using hlen)
      (by simpa only [sourceWordLayers_degree] using hdegree)
      (fun a n ha => hb a (sourceWordLayers_multiplier_base_mem K us ns ha))
      (sourceWordLayers_projection_mem K us ns hp) j s (by
        obtain ⟨a, ha, hs, hj⟩ := hang
        obtain ⟨n, hn⟩ := sourceWordLayers_member_layer K us ns ha
        exact ⟨a, n, hn, hs, hj⟩)
    rw [sourceWordLayers_maximum] at h
    exact h
  have hsum := hilbertSchmidt_layer_cube_sum_le hc hQ
    (sourceProjectionHeatBudget_nonneg Ω hfinite) (sourceWordMultiplierCount us) K j A hA
  change IsHilbertSchmidt (∑ ns, sourceLayerRightDefect Ω (sourceWordLayers K us ns)) ∧
    hilbertSchmidtNorm (∑ ns, sourceLayerRightDefect Ω (sourceWordLayers K us ns)) ≤
      Q * finiteLayerCubeBudget c (sourceWordMultiplierCount us) *
        Real.exp (-c * (j : ℝ)) * Real.sqrt (sourceProjectionHeatBudget Ω hfinite) at hsum
  rw [sourceWordLayers_defect_sum K hK] at hsum
  refine ⟨hsum.1, hsum.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (finiteLayerCubeBudget_mono hc ((sourceWordMultiplierCount_le_length us).trans hlen))
        hQ) (Real.exp_pos _).le) (Real.sqrt_nonneg _)

end HighDimensionalNeumannPolya
