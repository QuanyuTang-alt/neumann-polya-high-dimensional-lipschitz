module

public import HighDimensionalNeumannPolya.SourceLayerOverlap

/-!
Absolute, rather than squared, endpoint overlap for the single-position
trace. Cauchy--Schwarz is applied to the actual overlap and its support
intersection. This preserves displacement, layer, and angular decay.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceAbsoluteOverlap (f g : Point d → ℂ) (v ξ : Point d) : ℝ :=
  ‖f (physicalMomentum ξ)‖ * ‖g (physicalMomentum (ξ + v))‖

theorem sourceAbsoluteOverlap_nonneg (f g : Point d → ℂ) (v ξ : Point d) :
    0 ≤ sourceAbsoluteOverlap f g v ξ := mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem sourceAbsoluteOverlap_sq (f g : Point d → ℂ) (v ξ : Point d) :
    sourceAbsoluteOverlap f g v ξ ^ 2 = sourceEndpointOverlap f g v ξ := mul_pow _ _ _

theorem measurable_sourceAbsoluteOverlap {f g : Point d → ℂ}
    (hf : Continuous f) (hg : Continuous g) (v : Point d) :
    Measurable (sourceAbsoluteOverlap f g v) := by
  have hp : Continuous (physicalMomentum (d := d)) := by
    unfold physicalMomentum
    fun_prop
  exact ((hf.comp hp).norm.mul
    (((hg.comp hp).comp (continuous_id.add continuous_const)).norm)).measurable

theorem sourceAbsoluteOverlap_mul_intersection {ε : ℝ≥0} {t : ℝ}
    {f g : Point d → ℂ} (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g) (v ξ : Point d) :
    sourceAbsoluteOverlap f g v ξ * frozenIntersectionIndicator ε (t + 1) v ξ =
      sourceAbsoluteOverlap f g v ξ := by
  by_cases hmem : ξ ∈ frozenSupportIntersection ε (t + 1) v
  · rw [frozenIntersectionIndicator, indicator_of_mem hmem, mul_one]
  · rw [frozenIntersectionIndicator, indicator_of_notMem hmem, mul_zero]
    change ¬ (0 ≤ frozenXSymbol ε ((d : ℝ) / 2) (t + 1) ξ ∧
      0 ≤ frozenXSymbol ε ((d : ℝ) / 2) (t + 1) (ξ + v)) at hmem
    by_cases hx : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) (t + 1) ξ
    · have hy : frozenXSymbol ε ((d : ℝ) / 2) (t + 1) (ξ + v) < 0 :=
        lt_of_not_ge (fun h => hmem ⟨hx, h⟩)
      have hz : g (physicalMomentum (ξ + v)) = 0 := by
        apply hsg
        rw [physicalXSymbol_physicalMomentum]
        unfold frozenXSymbol at hy ⊢
        linarith only [hy]
      simp only [sourceAbsoluteOverlap, hz, norm_zero, mul_zero]
    · have hz : f (physicalMomentum ξ) = 0 := by
        apply hsf
        rw [physicalXSymbol_physicalMomentum]
        have hx' := lt_of_not_ge hx
        unfold frozenXSymbol at hx' ⊢
        linarith only [hx']
      simp only [sourceAbsoluteOverlap, hz, norm_zero, zero_mul]

theorem sourceAbsoluteOverlap_integrable_bound {ε : ℝ≥0} {t : ℝ}
    {f g : Point d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g) (v : Point d)
    (hi : Integrable (sourceEndpointOverlap f g v))
    (hj : Integrable (frozenIntersectionIndicator ε (t + 1) v)) :
    Integrable (sourceAbsoluteOverlap f g v) ∧
      (∫ ξ, sourceAbsoluteOverlap f g v ξ) ≤
        Real.sqrt (∫ ξ, sourceEndpointOverlap f g v ξ) *
          Real.sqrt (∫ ξ, frozenIntersectionIndicator ε (t + 1) v ξ) := by
  have he : (fun ξ => frozenIntersectionIndicator ε (t + 1) v ξ ^ 2) =
      frozenIntersectionIndicator ε (t + 1) v := by
    funext ξ
    by_cases hx : ξ ∈ frozenSupportIntersection ε (t + 1) v
    · simp only [frozenIntersectionIndicator, indicator_of_mem hx, one_pow]
    · simp only [frozenIntersectionIndicator, indicator_of_notMem hx,
        zero_pow (by decide : 2 ≠ 0)]
  have hF : MemLp (sourceAbsoluteOverlap f g v) 2 volume := by
    apply (memLp_two_iff_integrable_sq
      (measurable_sourceAbsoluteOverlap hf hg v).aestronglyMeasurable).mpr
    simpa only [sourceAbsoluteOverlap_sq] using hi
  have hG : MemLp (frozenIntersectionIndicator ε (t + 1) v) 2 volume :=
    (memLp_two_iff_integrable_sq
      (measurable_frozenIntersectionIndicator ε (t + 1) v).aestronglyMeasurable).mpr
      (by rw [he]; exact hj)
  have heprod : (fun ξ => sourceAbsoluteOverlap f g v ξ *
      frozenIntersectionIndicator ε (t + 1) v ξ) = sourceAbsoluteOverlap f g v :=
    funext (sourceAbsoluteOverlap_mul_intersection hsf hsg v)
  have hprod : Integrable (sourceAbsoluteOverlap f g v) := by
    rw [← heprod]
    exact hF.integrable_mul hG
  have hF' : MemLp (sourceAbsoluteOverlap f g v) (ENNReal.ofReal (2 : ℝ)) volume := by
    norm_num
    exact hF
  have hG' : MemLp (frozenIntersectionIndicator ε (t + 1) v)
      (ENNReal.ofReal (2 : ℝ)) volume := by
    norm_num
    exact hG
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (sourceAbsoluteOverlap_nonneg f g v))
    (Filter.Eventually.of_forall (frozenIntersectionIndicator_nonneg ε (t + 1) v)) hF' hG'
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  rw [heprod, he] at h
  simp only [sourceAbsoluteOverlap_sq] at h
  exact ⟨hprod, h⟩

theorem normalized_absolute_overlap_from_squares
    {I J H W A K L a b : ℝ} (hW : 0 < W) (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (_hI : 0 ≤ I) (_hJ : 0 ≤ J)
    (hH : H ≤ Real.sqrt I * Real.sqrt J)
    (hi : I / W ≤ A ^ 2 * K * Real.exp a)
    (hj : J / W ≤ L * Real.exp b) :
    H / W ≤ A * Real.sqrt K * Real.sqrt L * Real.exp ((a + b) / 2) := by
  have hi' : I ≤ A ^ 2 * K * Real.exp a * W := (div_le_iff₀ hW).mp hi
  have hj' : J ≤ L * Real.exp b * W := (div_le_iff₀ hW).mp hj
  have hC : 0 ≤ A ^ 2 * K * Real.exp a * W := by positivity
  have hD : 0 ≤ L * Real.exp b * W := by positivity
  have hroot := mul_le_mul (Real.sqrt_le_sqrt hi') (Real.sqrt_le_sqrt hj')
    (Real.sqrt_nonneg J) (Real.sqrt_nonneg _)
  apply (div_le_iff₀ hW).mpr
  refine (hH.trans hroot).trans_eq ?_
  have he : Real.sqrt (A ^ 2 * K * Real.exp a * W) *
      Real.sqrt (L * Real.exp b * W) =
        A * Real.sqrt K * Real.sqrt L * Real.exp ((a + b) / 2) * W := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hD]
    have hexp : Real.exp ((a + b) / 2) ^ 2 = Real.exp a * Real.exp b := by
      rw [pow_two, ← Real.exp_add, show (a + b) / 2 + (a + b) / 2 = a + b by ring,
        Real.exp_add]
    simp only [mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hL, hexp]
    ring
  exact he

theorem uniform_complex_source_layer_absolute_overlap (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
        ∀ f g : Point d → ℂ,
          ComplexPhysicalSourceSupported ε t f → ComplexPhysicalSourceSupported ε t g →
            ContDiff ℝ 1 f → ContDiff ℝ 1 g →
              ComplexSourcePolynomialControl ε t N C f →
                ComplexSourcePolynomialControl ε t M D g →
                  ∀ s u : Finset (Fin d),
                    ComplexPhysicalBandSupported s f → ComplexPhysicalBandSupported u g →
                      ∀ n m : ℕ, ∀ v : Point d,
                        Integrable (sourceAbsoluteOverlap
                          (physicalComplexSourceLayerPiece ε t n f)
                          (physicalComplexSourceLayerPiece ε t m g) v) ∧
                        ((∫ ξ : Point d, sourceAbsoluteOverlap
                          (physicalComplexSourceLayerPiece ε t n f)
                          (physicalComplexSourceLayerPiece ε t m g) v ξ) /
                            weyl d 1 ((d : ℝ) / 2) ≤
                          C * D * ((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M * K *
                            Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 128 -
                              fullWeightExponent ε * (max n m : ℕ) / 8 -
                                (max s.card u.card : ℕ) / 128)) := by
  obtain ⟨K₀, hK₀, D₀, hD₀, h₀⟩ := uniform_complex_source_layer_overlap ε hT N M
  obtain ⟨K₁, D₁, h₁⟩ := uniform_frozenIntersection ε
    (show 0 ≤ T + 1 by linarith only [hT])
  obtain ⟨D₂, hD₂⟩ := exists_nat_ge (4 * (T + 1 + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  let K := Real.sqrt K₀ * Real.sqrt (max K₁ 0)
  refine ⟨K, mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    max D₀ (max D₁ D₂), hD₀.trans (le_max_left _ _), ?_⟩
  intro d hd t ht htT C D hC hD f g hsf hsg hf hg hc hd' s u hs hu n m v
  have hd₀ : D₀ ≤ d := (le_max_left _ _).trans hd
  have hd₁ : D₁ ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hd₂ : (D₂ : ℝ) ≤ d := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have hp : 2 * (|t + 1 + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 1 + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD₂, hd₂, htT]
  let a := physicalComplexSourceLayerPiece ε t n f
  let b := physicalComplexSourceLayerPiece ε t m g
  obtain ⟨hi, hb⟩ := h₀ d hd₀ t ht htT C D hC hD f g hsf hsg hf hg hc hd' s u hs hu n m v
  have hj := integrable_frozenIntersectionIndicator ε (t + 1) hp v
  obtain ⟨hai, ha⟩ := sourceAbsoluteOverlap_integrable_bound
    (contDiff_physicalComplexSourceLayerPiece t n hf).continuous
    (contDiff_physicalComplexSourceLayerPiece t m hg).continuous
    (hsf.layerPiece n) (hsg.layerPiece m) v hi hj
  refine ⟨hai, ?_⟩
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by have h := hD₀.trans hd₀; positivity)
  have hji : (∫ ξ : Point d, frozenIntersectionIndicator ε (t + 1) v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ max K₁ 0 := by
    have h := h₁ d hd₁ (t + 1) (by linarith only [ht])
      (add_le_add htT (le_refl 1)) v
    exact h.trans ((mul_le_mul_of_nonneg_right (le_max_left K₁ 0) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (le_max_right K₁ 0)
        (Real.exp_le_one_iff.mpr (by
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (fullWeightExponent_pos ε).le)
              (sq_nonneg (momentumLength v))) (by norm_num)))))
  have hsq : (∫ ξ, sourceEndpointOverlap a b v ξ) / weyl d 1 ((d : ℝ) / 2) ≤
      (C * D * ((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M) ^ 2 * K₀ *
        Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 64 -
          fullWeightExponent ε * (max n m : ℕ) / 4 - (max s.card u.card : ℕ) / 64) := by
    convert hb using 1
    simp only [mul_pow, ← pow_mul]
    ring
  have h := normalized_absolute_overlap_from_squares hw (by positivity) hK₀
    (le_max_right K₁ 0) (integral_nonneg (sourceEndpointOverlap_nonneg a b v))
    (integral_nonneg (frozenIntersectionIndicator_nonneg ε (t + 1) v)) ha hsq
    (show (∫ ξ : Point d, frozenIntersectionIndicator ε (t + 1) v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ max K₁ 0 * Real.exp 0 by simpa only [Real.exp_zero, mul_one])
  exact h.trans_eq (by
    dsimp only [K]
    have he : (-fullWeightExponent ε * momentumLength v ^ 2 / 64 -
        fullWeightExponent ε * (max n m : ℕ) / 4 - (max s.card u.card : ℕ) / 64 + 0) / 2 =
      -fullWeightExponent ε * momentumLength v ^ 2 / 128 -
        fullWeightExponent ε * (max n m : ℕ) / 8 - (max s.card u.card : ℕ) / 128 := by ring
    rw [he]
    ring)

end HighDimensionalNeumannPolya
