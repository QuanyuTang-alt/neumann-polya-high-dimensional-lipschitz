module

public import HighDimensionalNeumannPolya.OriginalAngularVolume

/-!
The manuscript's angular volume bound on arbitrary actual supports in an
ordinary or central angular region. Ordinary indices are numbered from
one; the central index is d+1. Neither the active ordinary coordinate nor
any radial region is truncated.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem original_supportVolume_le_band (ε : ℝ≥0) (N : ℕ) {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hp : 2 * (|t + 1| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (s : Finset (Fin d)) (A : Set (Point d))
    (hA : A ⊆ physicalMomentum ⁻¹' coordinateBand s (1 / 5)) :
    (∫ ξ in A, originalFrequencyVolumeWeight ε N c t e ξ) ≤
      ∫ ξ : Point d, originalBandFrequencyVolumeWeight ε N c t e s ξ := by
  have hi := integrable_originalFrequencyVolumeWeight ε N hc ht hp e
  have hset : MeasurableSet (physicalMomentum (d := d) ⁻¹' coordinateBand s (1 / 5)) :=
    (measurableSet_coordinateBand s _).preimage (by unfold physicalMomentum; fun_prop)
  rw [originalBandFrequencyVolumeWeight, integral_indicator hset]
  exact setIntegral_mono_set hi.integrableOn
    (Filter.Eventually.of_forall (originalFrequencyVolumeWeight_nonneg ε N c t e))
    (Filter.Eventually.of_forall hA)

theorem uniform_originalAngularSupportVolume (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ e : Point d, ‖e‖ = 1 →
        ∀ s : Finset (Fin d), ∀ A : Set (Point d),
          A ⊆ physicalMomentum ⁻¹' coordinateBand s (1 / 5) →
            (∫ ξ in A, originalFrequencyVolumeWeight ε N
              (fullWeightExponent ε) t e ξ) / weyl d 1 ((d : ℝ) / 2) ≤
                C * Real.exp (-(s.card : ℝ) / 32) := by
  obtain ⟨C, hC, D, hD⟩ := uniform_originalBandFrequencyVolumeWeight ε hT N
  obtain ⟨D', hD'⟩ := exists_nat_ge (4 * (T + 1 + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨C, hC, max D (max D' 4), ?_⟩
  intro d hd t ht htT e he s A hA
  have hDd : (D' : ℝ) ≤ d := by
    exact_mod_cast (le_max_left D' 4).trans ((le_max_right D _).trans hd)
  have hp : 2 * (|t + 1| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by linarith only [ht] : 0 ≤ t + 1)]
    linarith only [hD', hDd, htT]
  have hd4 : (4 : ℝ) ≤ d := by
    exact_mod_cast (le_max_right D' 4).trans ((le_max_right D _).trans hd)
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by linarith only [hd4])
  exact (div_le_div_of_nonneg_right (original_supportVolume_le_band ε N
    (fullWeightExponent_pos ε).le ht hp e s A hA) hw.le).trans
      (hD d ((le_max_left D _).trans hd) t ht htT e he s)

theorem uniform_originalOrdinarySupportVolume (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ e : Point d, ‖e‖ = 1 →
        ∀ j : Fin d, ∀ A : Set (Point d),
          (∀ ξ ∈ A, ∀ i : Fin d, i < j → |(physicalMomentum ξ) i| ≤ 1 / 5) →
            (∫ ξ in A, originalFrequencyVolumeWeight ε N
              (fullWeightExponent ε) t e ξ) / weyl d 1 ((d : ℝ) / 2) ≤
                C * Real.exp (-((j.val : ℝ) + 1) / 32) := by
  obtain ⟨C, hC, D, hD⟩ := uniform_originalAngularSupportVolume ε hT N
  refine ⟨C * Real.exp (1 / 32), mul_nonneg hC (Real.exp_pos _).le, D, ?_⟩
  intro d hd t ht htT e he j A hA
  have h := hD d hd t ht htT e he (Finset.Iio j) A (by
    intro ξ hξ i hi
    exact hA ξ hξ i (Finset.mem_Iio.mp hi))
  simp only [Fin.card_Iio] at h
  exact h.trans_eq (by
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    ring)

theorem uniform_originalCentralSupportVolume (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ e : Point d, ‖e‖ = 1 →
        ∀ A : Set (Point d),
          (∀ ξ ∈ A, ∀ i : Fin d, |(physicalMomentum ξ) i| ≤ 1 / 5) →
            (∫ ξ in A, originalFrequencyVolumeWeight ε N
              (fullWeightExponent ε) t e ξ) / weyl d 1 ((d : ℝ) / 2) ≤
                C * Real.exp (-((d : ℝ) + 1) / 32) := by
  obtain ⟨C, hC, D, hD⟩ := uniform_originalAngularSupportVolume ε hT N
  refine ⟨C * Real.exp (1 / 32), mul_nonneg hC (Real.exp_pos _).le, D, ?_⟩
  intro d hd t ht htT e he A hA
  have h := hD d hd t ht htT e he Finset.univ A (by
    intro ξ hξ i _
    exact hA ξ hξ i)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact h.trans_eq (by
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    ring)

theorem originalVolume_same_exponent (ε : ℝ≥0) {j : ℝ} (hj : 0 ≤ j) :
    Real.exp (-j / 32) ≤ Real.exp (-(fullWeightExponent ε) * j) := by
  apply Real.exp_le_exp.mpr
  have hsmall : fullWeightExponent ε ≤ 1 / 32 := by
    linarith only [fullWeightExponent_le ε]
  have hm := mul_le_mul_of_nonneg_right hsmall hj
  linarith only [hm]

theorem original_sg_volume_ordinary (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ e : Point d, ‖e‖ = 1 →
        ∀ j : Fin d, ∀ A : Set (Point d),
          (∀ ξ ∈ A, ∀ i : Fin d, i < j → |(physicalMomentum ξ) i| ≤ 1 / 5) →
            (∫ ξ in A, originalFrequencyVolumeWeight ε N
              (fullWeightExponent ε) t e ξ) / weyl d 1 ((d : ℝ) / 2) ≤
                C * Real.exp (-(fullWeightExponent ε) * ((j.val : ℝ) + 1)) := by
  obtain ⟨C, hC, D, hD⟩ := uniform_originalOrdinarySupportVolume ε hT N
  refine ⟨C, hC, D, ?_⟩
  intro d hd t ht htT e he j A hA
  exact (hD d hd t ht htT e he j A hA).trans (mul_le_mul_of_nonneg_left
    (originalVolume_same_exponent ε (by positivity : 0 ≤ (j.val : ℝ) + 1)) hC)

theorem original_sg_volume_central (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ e : Point d, ‖e‖ = 1 →
        ∀ A : Set (Point d),
          (∀ ξ ∈ A, ∀ i : Fin d, |(physicalMomentum ξ) i| ≤ 1 / 5) →
            (∫ ξ in A, originalFrequencyVolumeWeight ε N
              (fullWeightExponent ε) t e ξ) / weyl d 1 ((d : ℝ) / 2) ≤
                C * Real.exp (-(fullWeightExponent ε) * ((d : ℝ) + 1)) := by
  obtain ⟨C, hC, D, hD⟩ := uniform_originalCentralSupportVolume ε hT N
  refine ⟨C, hC, D, ?_⟩
  intro d hd t ht htT e he A hA
  exact (hD d hd t ht htT e he A hA).trans (mul_le_mul_of_nonneg_left
    (originalVolume_same_exponent ε (by positivity : 0 ≤ (d : ℝ) + 1)) hC)

theorem original_sg_volume_unrestricted (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ e : Point d, ‖e‖ = 1 →
        ∀ A : Set (Point d),
          (∫ ξ in A, originalFrequencyVolumeWeight ε N
            (fullWeightExponent ε) t e ξ) / weyl d 1 ((d : ℝ) / 2) ≤ C := by
  obtain ⟨C, hC, D, hD⟩ := uniform_originalAngularSupportVolume ε hT N
  refine ⟨C, hC, D, ?_⟩
  intro d hd t ht htT e he A
  have h := hD d hd t ht htT e he ∅ A (by
    intro ξ _ i hi
    exact False.elim (Finset.notMem_empty i hi))
  simpa only [Finset.card_empty, Nat.cast_zero, neg_zero, zero_div,
    Real.exp_zero, mul_one] using h

end HighDimensionalNeumannPolya
