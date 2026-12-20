module

public import HighDimensionalNeumannPolya.SourcePhysicalSupport

/-!
Squared integrals of actual supported symbols and their derivatives.
Both a lower X+g cutoff and closed angular support give exponential
decay, without assuming any square-integral or commutator estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalLayerCoordinate (ε : ℝ≥0) (t : ℝ) (y : Point d) : ℝ :=
  physicalXSymbol ε ((d : ℝ) / 2) t y + physicalRegularization ε y

theorem contDiff_physicalLayerCoordinate (ε : ℝ≥0) (t : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (physicalLayerCoordinate (d := d) ε t) :=
  (contDiff_physicalXSymbol ε _ t).add (contDiff_physicalRegularization ε)

theorem physicalLayerCoordinate_physicalMomentum (ε : ℝ≥0) (t : ℝ) (ξ : Point d) :
    physicalLayerCoordinate ε t (physicalMomentum ξ) =
      frozenXSymbol ε ((d : ℝ) / 2) t ξ + regularization ε ξ := by
  rw [physicalLayerCoordinate, physicalXSymbol_physicalMomentum,
    physicalRegularization_physicalMomentum]

theorem originalFrequencyVolumeWeight_zero_le_exponential (ε : ℝ≥0) (N : ℕ)
    {c t H : ℝ} (hc : 0 ≤ c) (e ξ : Point d)
    (hH : H ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ + regularization ε ξ) :
    originalFrequencyVolumeWeight ε N 0 t e ξ ≤
      Real.exp (-c * H) * originalFrequencyVolumeWeight ε N c t e ξ := by
  rw [originalFrequencyVolumeWeight_literal, originalFrequencyVolumeWeight_literal]
  split_ifs with hx
  · simp only [zero_mul, Real.exp_zero, mul_one]
    have hE : 1 ≤ Real.exp (-c * H) *
        Real.exp (c * (frozenXSymbol ε ((d : ℝ) / 2) t ξ + regularization ε ξ)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have hm := mul_le_mul_of_nonneg_left hH hc
      linarith only [hm]
    have hp : 0 ≤ (1 + max (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0 +
        regularization ε ξ + |⟪physicalMomentum ξ, e⟫_ℝ|) ^ N := by
      exact pow_nonneg (sourcePolynomialBase_nonneg ε t e ξ) N
    calc
      _ = (1 + max (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0 +
        regularization ε ξ + |⟪physicalMomentum ξ, e⟫_ℝ|) ^ N * 1 := by ring
      _ ≤ (1 + max (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0 +
        regularization ε ξ + |⟪physicalMomentum ξ, e⟫_ℝ|) ^ N *
          (Real.exp (-c * H) * Real.exp (c *
            (frozenXSymbol ε ((d : ℝ) / 2) t ξ + regularization ε ξ))) :=
        mul_le_mul_of_nonneg_left hE hp
      _ = _ := by ring
  · simp only [mul_zero, le_refl]

theorem PhysicalSourceSupported.angular_lower_square_bounds
    {ε : ℝ≥0} {t C H c : ℝ} {N : ℕ} {f : Point d → ℝ}
    {s : Finset (Fin d)} (hs : PhysicalSourceSupported ε t f)
    (hb : PhysicalBandSupported s f)
    (hl : PhysicalLowerSupported (physicalLayerCoordinate ε t) H f)
    (hc : SourcePolynomialControl ε t N C f) (hce : 0 ≤ c)
    (e : Point d) (he : ‖e‖ = 1) (ξ : Point d) :
    physicalRealSymbol f ξ ^ 2 ≤ C ^ 2 * Real.exp (-c * H) *
      originalBandFrequencyVolumeWeight ε (2 * N) c t e s ξ ∧
    (fderiv ℝ f (physicalMomentum ξ) e) ^ 2 ≤ C ^ 2 * Real.exp (-c * H) *
      originalBandFrequencyVolumeWeight ε (2 * N) c t e s ξ := by
  by_cases hband : physicalMomentum ξ ∈ coordinateBand s (1 / 5)
  · rw [originalBandFrequencyVolumeWeight,
      indicator_of_mem (show ξ ∈ physicalMomentum ⁻¹' coordinateBand s (1 / 5) from hband)]
    by_cases hH : H ≤ physicalLayerCoordinate ε t (physicalMomentum ξ)
    · rw [physicalLayerCoordinate_physicalMomentum] at hH
      have hw := mul_le_mul_of_nonneg_left
        (originalFrequencyVolumeWeight_zero_le_exponential ε (2 * N) hce e ξ hH) (sq_nonneg C)
      exact ⟨(hs.square_bounds hc e he ξ).1.trans (hw.trans_eq (by ring)),
        (hs.square_bounds hc e he ξ).2.trans (hw.trans_eq (by ring))⟩
    · have hz := hl _ (lt_of_not_ge hH)
      have hd := hl.fderiv_zero (contDiff_physicalLayerCoordinate ε t (n := ⊤)).continuous
        _ (lt_of_not_ge hH)
      rw [physicalRealSymbol, hz, hd]
      constructor <;> simp only [zero_pow (by decide : 2 ≠ 0), zero_apply] <;>
        exact mul_nonneg (mul_nonneg (sq_nonneg C) (Real.exp_pos _).le)
          (originalFrequencyVolumeWeight_nonneg ε (2 * N) c t e ξ)
  · have hz := hb _ hband
    have hd := hb.fderiv_zero hband
    rw [originalBandFrequencyVolumeWeight,
      indicator_of_notMem (show ξ ∉ physicalMomentum ⁻¹' coordinateBand s (1 / 5) from hband),
      physicalRealSymbol, hz, hd]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_apply, mul_zero, le_refl, and_self]

theorem PhysicalSourceSupported.integrable_source_squares {ε : ℝ≥0} {t C : ℝ}
    {N : ℕ} {f : Point d → ℝ} (hs : PhysicalSourceSupported ε t f)
    (hf : ContDiff ℝ 1 f) (hc : SourcePolynomialControl ε t N C f) (ht : 0 ≤ t)
    (hp : 2 * (|t + 1| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    Integrable (fun ξ => physicalRealSymbol f ξ ^ 2) ∧
      Integrable (fun ξ => (fderiv ℝ f (physicalMomentum ξ) e) ^ 2) := by
  have henv := (integrable_originalFrequencyVolumeWeight ε (2 * N) (le_refl 0) ht hp e).const_mul
    (C ^ 2)
  constructor
  · apply henv.mono'
    · exact ((contDiff_physicalRealSymbol hf).continuous.pow 2).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (hs.square_bounds hc e he ξ).1
  · apply henv.mono'
    · have hcont : Continuous (fun ξ => fderiv ℝ f (physicalMomentum ξ) e) :=
        ((hf.continuous_fderiv (by norm_num)).comp
          (show Continuous (physicalMomentum (d := d)) from
            (by unfold physicalMomentum; fun_prop))).clm_apply continuous_const
      exact (hcont.pow 2).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (hs.square_bounds hc e he ξ).2

theorem PhysicalSourceSupported.normalized_angular_lower_squares_le (hd : 4 ≤ d)
    {ε : ℝ≥0} {t C H c M : ℝ} {N : ℕ} {f : Point d → ℝ} {s : Finset (Fin d)}
    (hs : PhysicalSourceSupported ε t f) (hf : ContDiff ℝ 1 f)
    (hb : PhysicalBandSupported s f)
    (hl : PhysicalLowerSupported (physicalLayerCoordinate ε t) H f)
    (hc : SourcePolynomialControl ε t N C f) (hce : 0 ≤ c) (ht : 0 ≤ t)
    (hp : 2 * (|t + 1| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1)
    (hm : (∫ ξ : Point d, originalBandFrequencyVolumeWeight ε (2 * N) c t e s ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ M) :
    ((∫ ξ : Point d, physicalRealSymbol f ξ ^ 2) / weyl d 1 ((d : ℝ) / 2) ≤
      C ^ 2 * Real.exp (-c * H) * M) ∧
    ((∫ ξ : Point d, (fderiv ℝ f (physicalMomentum ξ) e) ^ 2) /
      weyl d 1 ((d : ℝ) / 2) ≤ C ^ 2 * Real.exp (-c * H) * M) := by
  obtain ⟨hi, hD⟩ := hs.integrable_source_squares hf hc ht hp e he
  have hset : MeasurableSet (physicalMomentum (d := d) ⁻¹' coordinateBand s (1 / 5)) :=
    (measurableSet_coordinateBand s _).preimage (by unfold physicalMomentum; fun_prop)
  have henv := ((integrable_originalFrequencyVolumeWeight ε (2 * N) hce ht hp e).indicator hset).const_mul
    (C ^ 2 * Real.exp (-c * H))
  have hv := integral_mono hi henv
    (fun ξ => (hs.angular_lower_square_bounds hb hl hc hce e he ξ).1)
  have hd' := integral_mono hD henv
    (fun ξ => (hs.angular_lower_square_bounds hb hl hc hce e he ξ).2)
  change (∫ ξ, physicalRealSymbol f ξ ^ 2) ≤
    ∫ ξ, (C ^ 2 * Real.exp (-c * H)) * originalBandFrequencyVolumeWeight ε (2 * N) c t e s ξ at hv
  change (∫ ξ, (fderiv ℝ f (physicalMomentum ξ) e) ^ 2) ≤
    ∫ ξ, (C ^ 2 * Real.exp (-c * H)) * originalBandFrequencyVolumeWeight ε (2 * N) c t e s ξ at hd'
  rw [integral_const_mul] at hv hd'
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hM := mul_le_mul_of_nonneg_left hm (mul_nonneg (sq_nonneg C) (Real.exp_pos (-c * H)).le)
  exact ⟨((div_le_div_of_nonneg_right hv hw.le).trans_eq (by rw [mul_div_assoc])).trans hM,
    ((div_le_div_of_nonneg_right hd' hw.le).trans_eq (by rw [mul_div_assoc])).trans hM⟩

theorem uniform_source_angular_lower_squares (ε : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∀ C H : ℝ, ∀ f : Point d → ℝ, PhysicalSourceSupported ε t f → ContDiff ℝ 1 f →
        SourcePolynomialControl ε t N C f → ∀ s : Finset (Fin d), PhysicalBandSupported s f →
          PhysicalLowerSupported (physicalLayerCoordinate ε t) H f →
            ∀ e : Point d, ‖e‖ = 1 →
              ((∫ ξ : Point d, physicalRealSymbol f ξ ^ 2) / weyl d 1 ((d : ℝ) / 2) ≤
                C ^ 2 * K * Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32)) ∧
              ((∫ ξ : Point d, (fderiv ℝ f (physicalMomentum ξ) e) ^ 2) /
                weyl d 1 ((d : ℝ) / 2) ≤
                  C ^ 2 * K * Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32)) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_originalBandFrequencyVolumeWeight ε hT (2 * N)
  obtain ⟨D', hD'⟩ := exists_nat_ge (4 * (T + 1 + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨K, hK, max D (max D' 4), ?_⟩
  intro d hd t ht htT C H f hs hf hc s hb hl e he
  have hd4 : 4 ≤ d := (le_max_right D' 4).trans ((le_max_right D _).trans hd)
  have hDd : (D' : ℝ) ≤ d := by
    exact_mod_cast (le_max_left D' 4).trans ((le_max_right D _).trans hd)
  have hp : 2 * (|t + 1| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by linarith only [ht] : 0 ≤ t + 1)]
    linarith only [hD', hDd, htT]
  have h := hs.normalized_angular_lower_squares_le hd4 hf hb hl hc
    (fullWeightExponent_pos ε).le ht hp e he
      (hD d ((le_max_left D _).trans hd) t ht htT e he s)
  have heq : C ^ 2 * Real.exp (-(fullWeightExponent ε) * H) *
      (K * Real.exp (-(s.card : ℝ) / 32)) =
        C ^ 2 * K * Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32) := by
    rw [sub_eq_add_neg, Real.exp_add, neg_div]
    ring
  exact ⟨h.1.trans_eq heq, h.2.trans_eq heq⟩

end HighDimensionalNeumannPolya
