module

public import HighDimensionalNeumannPolya.SourceLayerSquaredMass
public import HighDimensionalNeumannPolya.SourceAngularMoments

/-!
Actual directional momentum squares of complex source layers. The
unit direction is arbitrary, and the constants are selected before
the dimension, source, layer, angular band and direction.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem complex_source_directional_square_envelope
    {ε : ℝ≥0} {t C H c : ℝ} {N : ℕ} {f : Point d → ℂ}
    {s : Finset (Fin d)} (hs : ComplexPhysicalSourceSupported ε t f)
    (hb : ComplexPhysicalBandSupported s f)
    (hl : ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H f)
    (hc : ComplexSourcePolynomialControl ε t N C f) (_hC : 0 ≤ C) (hce : 0 ≤ c)
    (e : Point d) (he : ‖e‖ = 1) (ξ : Point d) :
    ‖f (physicalMomentum ξ)‖ ^ 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ^ 2 ≤
      C ^ 2 * Real.exp (-c * H) *
        originalBandFrequencyVolumeWeight ε (2 * (N + 1)) c t e s ξ := by
  by_cases hband : physicalMomentum ξ ∈ coordinateBand s (1 / 5)
  · rw [originalBandFrequencyVolumeWeight,
      indicator_of_mem (show ξ ∈ physicalMomentum ⁻¹' coordinateBand s (1 / 5) from hband)]
    by_cases hx : -1 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
    · by_cases hH : H ≤ physicalLayerCoordinate ε t (physicalMomentum ξ)
      · have hval := (hc e he ξ hx).1
        have hB := sourcePolynomialBase_nonneg ε t e ξ
        have hdot : |⟪physicalMomentum ξ, e⟫_ℝ| ≤ sourcePolynomialBase ε t e ξ := by
          unfold sourcePolynomialBase
          have hg := regularization_nonneg ε ξ
          have hm := le_max_right (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0
          linarith only [hg, hm]
        have hsq := mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) hval 2)
          (pow_le_pow_left₀ (abs_nonneg _) hdot 2)
          (sq_nonneg _) (sq_nonneg _)
        have hbase : ‖f (physicalMomentum ξ)‖ ^ 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ^ 2 ≤
            C ^ 2 * originalFrequencyVolumeWeight ε (2 * (N + 1)) 0 t e ξ := by
          rw [originalFrequencyVolumeWeight_literal, ite_eq_left hx, zero_mul, Real.exp_zero,
            mul_one]
          change _ ≤ C ^ 2 * sourcePolynomialBase ε t e ξ ^ (2 * (N + 1))
          convert hsq using 1
          rw [mul_pow, ← pow_mul, show N * 2 = 2 * N by omega,
            show 2 * (N + 1) = 2 * N + 2 by omega, pow_add]
          ring
        rw [physicalLayerCoordinate_physicalMomentum] at hH
        exact hbase.trans ((mul_le_mul_of_nonneg_left
          (originalFrequencyVolumeWeight_zero_le_exponential ε (2 * (N + 1)) hce e ξ hH)
          (sq_nonneg C)).trans_eq (by ring))
      · have hz := hl _ (lt_of_not_ge hH)
        rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
        exact mul_nonneg (mul_nonneg (sq_nonneg C) (Real.exp_pos _).le)
          (originalFrequencyVolumeWeight_nonneg ε _ c t e ξ)
    · have hz : f (physicalMomentum ξ) = 0 := by
        apply hs
        rw [physicalXSymbol_physicalMomentum]
        exact lt_of_not_ge hx
      rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact mul_nonneg (mul_nonneg (sq_nonneg C) (Real.exp_pos _).le)
        (originalFrequencyVolumeWeight_nonneg ε _ c t e ξ)
  · have hz := hb _ hband
    rw [originalBandFrequencyVolumeWeight,
      indicator_of_notMem (show ξ ∉ physicalMomentum ⁻¹' coordinateBand s (1 / 5) from hband),
      hz, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero]

theorem complex_source_directional_square_integrable_and_le
    (hd : 4 ≤ d) {ε : ℝ≥0} {t C H c M : ℝ} {N : ℕ} {f : Point d → ℂ}
    {s : Finset (Fin d)} (hs : ComplexPhysicalSourceSupported ε t f)
    (hf : ContDiff ℝ 1 f) (hb : ComplexPhysicalBandSupported s f)
    (hl : ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H f)
    (hc : ComplexSourcePolynomialControl ε t N C f) (hC : 0 ≤ C) (hce : 0 ≤ c)
    (ht : 0 ≤ t)
    (hp : 2 * (|t + 1| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1)
    (hm : (∫ ξ : Point d, originalBandFrequencyVolumeWeight ε (2 * (N + 1)) c t e s ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ M) :
    Integrable (fun ξ : Point d =>
      ‖f (physicalMomentum ξ)‖ ^ 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ^ 2) ∧
    (∫ ξ : Point d, ‖f (physicalMomentum ξ)‖ ^ 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ^ 2) /
      weyl d 1 ((d : ℝ) / 2) ≤ C ^ 2 * Real.exp (-c * H) * M := by
  have hset : MeasurableSet (physicalMomentum (d := d) ⁻¹' coordinateBand s (1 / 5)) :=
    (measurableSet_coordinateBand s _).preimage (by unfold physicalMomentum; fun_prop)
  have hi := ((integrable_originalFrequencyVolumeWeight ε (2 * (N + 1)) hce ht hp e).indicator
    hset).const_mul (C ^ 2 * Real.exp (-c * H))
  have hmom : AEStronglyMeasurable (fun ξ : Point d =>
      ‖f (physicalMomentum ξ)‖ ^ 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ^ 2) volume := by
    have hphys : Continuous (physicalMomentum (d := d)) := by unfold physicalMomentum; fun_prop
    exact (((hf.continuous.comp hphys).norm.pow 2).mul
      ((hphys.inner continuous_const).abs.pow 2)).aestronglyMeasurable
  have hbnd := complex_source_directional_square_envelope hs hb hl hc hC hce e he
  have hgi : Integrable (fun ξ : Point d =>
      ‖f (physicalMomentum ξ)‖ ^ 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ^ 2) :=
    hi.mono' hmom (Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hbnd ξ)
  refine ⟨hgi, ?_⟩
  have hv := integral_mono hgi hi hbnd
  change _ ≤ ∫ ξ, (C ^ 2 * Real.exp (-c * H)) *
    originalBandFrequencyVolumeWeight ε (2 * (N + 1)) c t e s ξ at hv
  rw [integral_const_mul] at hv
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  exact ((div_le_div_of_nonneg_right hv hw.le).trans_eq (by rw [mul_div_assoc])).trans
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (sq_nonneg C) (Real.exp_pos _).le))

theorem uniform_complex_source_layer_directional_square (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C : ℝ, 0 ≤ C →
        ∀ f : Point d → ℂ, ComplexPhysicalSourceSupported ε t f → ContDiff ℝ 1 f →
          ComplexSourcePolynomialControl ε t N C f → ∀ s : Finset (Fin d),
            ComplexPhysicalBandSupported s f → ∀ n : ℕ, ∀ e : Point d, ‖e‖ = 1 →
              Integrable (fun ξ : Point d =>
                ‖physicalComplexSourceLayerPiece ε t n f (physicalMomentum ξ)‖ ^ 2 *
                  |⟪physicalMomentum ξ, e⟫_ℝ| ^ 2) ∧
              (∫ ξ : Point d,
                ‖physicalComplexSourceLayerPiece ε t n f (physicalMomentum ξ)‖ ^ 2 *
                  |⟪physicalMomentum ξ, e⟫_ℝ| ^ 2) / weyl d 1 ((d : ℝ) / 2) ≤
                    C ^ 2 * K * Real.exp (-fullWeightExponent ε * (n : ℝ) -
                      (s.card : ℝ) / 32) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_originalBandFrequencyVolumeWeight ε hT (2 * (N + 1 + 1))
  obtain ⟨D', hD'⟩ := exists_nat_ge (4 * (T + 1 + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨4 * sourceLayerConstant ε ^ 2 * K * Real.exp (fullWeightExponent ε),
    by positivity, max D (max D' 4), (le_max_right D' 4).trans (le_max_right D _), ?_⟩
  intro d hd t ht htT C hC f hs hf hc s hb n e he
  have hd4 : 4 ≤ d := ((le_max_right D' 4).trans (le_max_right D _)).trans hd
  have hDd : (D' : ℝ) ≤ d := by
    exact_mod_cast ((le_max_left D' 4).trans (le_max_right D _)).trans hd
  have hp : 2 * (|t + 1| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by linarith only [ht] : 0 ≤ t + 1)]
    linarith only [hD', hDd, htT]
  have h := complex_source_directional_square_integrable_and_le hd4 (hs.layerPiece n)
    (contDiff_physicalComplexSourceLayerPiece t n hf) (hb.layerPiece n)
    (hs.layerPiece_lowerSupported n) (hc.layerPiece hf hC n)
    (mul_nonneg (mul_nonneg (by norm_num) hC) (sourceLayerConstant_nonneg ε))
    (fullWeightExponent_pos ε).le ht hp e he
    (hD d ((le_max_left D _).trans hd) t ht htT e he s)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [show -fullWeightExponent ε * ((n : ℝ) - 1) =
    fullWeightExponent ε + (-fullWeightExponent ε * (n : ℝ)) by ring, Real.exp_add,
    show -fullWeightExponent ε * (n : ℝ) - (s.card : ℝ) / 32 =
      -fullWeightExponent ε * (n : ℝ) + (-(s.card : ℝ) / 32) by ring, Real.exp_add]
  ring

theorem directional_square_unit_to_all
    (a : Point d → ℂ) {M : ℝ} (_hM : 0 ≤ M)
    (hunit : ∀ e : Point d, ‖e‖ = 1 →
      Integrable (fun ξ : Point d => ‖a ξ‖ ^ 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ^ 2) ∧
        (∫ ξ : Point d, ‖a ξ‖ ^ 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ^ 2) ≤ M)
    (v : Point d) :
    Integrable (fun ξ : Point d => ‖a ξ‖ ^ 2 * |⟪physicalMomentum ξ, v⟫_ℝ| ^ 2) ∧
      (∫ ξ : Point d, ‖a ξ‖ ^ 2 * |⟪physicalMomentum ξ, v⟫_ℝ| ^ 2) ≤ M * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp only [hv, inner_zero_right, abs_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, norm_zero, integral_zero]
    exact ⟨integrable_zero _ _ _, le_refl _⟩
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let e : Point d := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ hn]
    have hve : v = ‖v‖ • e := by
      dsimp only [e]
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hpair (ξ : Point d) :
        ‖a ξ‖ ^ 2 * |⟪physicalMomentum ξ, v⟫_ℝ| ^ 2 =
          ‖v‖ ^ 2 * (‖a ξ‖ ^ 2 * |⟪physicalMomentum ξ, e⟫_ℝ| ^ 2) := by
      conv_lhs => rw [hve]
      rw [inner_smul_right, abs_mul, abs_of_nonneg (norm_nonneg _), mul_pow]
      ring
    have hi := ((hunit e he).1.const_mul (‖v‖ ^ 2)).congr
      (Eventually.of_forall fun ξ => (hpair ξ).symm)
    refine ⟨hi, ?_⟩
    simp_rw [hpair, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hunit e he).2 (sq_nonneg _)).trans_eq (mul_comm _ _)

theorem uniform_complex_source_layer_all_directional_squares (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C : ℝ, 0 ≤ C →
        ∀ f : Point d → ℂ, ComplexPhysicalSourceSupported ε t f → ContDiff ℝ 1 f →
          ComplexSourcePolynomialControl ε t N C f → ∀ s : Finset (Fin d),
            ComplexPhysicalBandSupported s f → ∀ n : ℕ, ∀ v : Point d,
              Integrable (fun ξ : Point d =>
                ‖physicalComplexSourceLayerPiece ε t n f (physicalMomentum ξ)‖ ^ 2 *
                  |⟪physicalMomentum ξ, v⟫_ℝ| ^ 2) ∧
              (∫ ξ : Point d,
                ‖physicalComplexSourceLayerPiece ε t n f (physicalMomentum ξ)‖ ^ 2 *
                  |⟪physicalMomentum ξ, v⟫_ℝ| ^ 2) ≤
                    (C ^ 2 * K * Real.exp (-fullWeightExponent ε * (n : ℝ) -
                      (s.card : ℝ) / 32) * weyl d 1 ((d : ℝ) / 2)) * ‖v‖ ^ 2 := by
  obtain ⟨K, hK, D, hD4, hD⟩ := uniform_complex_source_layer_directional_square ε hT N
  refine ⟨K, hK, D, hD4, ?_⟩
  intro d hd t ht htT C hC f hs hf hc s hb n v
  have hd4 : 4 ≤ d := hD4.trans hd
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  exact directional_square_unit_to_all _ (by positivity) (fun e he => by
    have h := hD d hd t ht htT C hC f hs hf hc s hb n e he
    exact ⟨h.1, (div_le_iff₀ hw).mp h.2⟩) v

end HighDimensionalNeumannPolya
