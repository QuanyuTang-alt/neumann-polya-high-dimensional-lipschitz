module

public import HighDimensionalNeumannPolya.SupportedFixedProducts

/-!
Actual high-endpoint support of a smooth momentum symbol and its derivative.
The resulting Hilbert--Schmidt bounds retain the relative heat factor
and gain an exponential in the endpoint, or its square for regularization.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def PhysicalLowerSupported (b : Point d → ℝ) (H : ℝ) (f : Point d → ℝ) : Prop :=
  ∀ y, b y < H → f y = 0

theorem PhysicalLowerSupported.fderiv_zero {b f : Point d → ℝ} {H : ℝ}
    (hs : PhysicalLowerSupported b H f) (hb : Continuous b) (y : Point d)
    (hy : b y < H) : fderiv ℝ f y = 0 := by
  have he : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hb.continuousAt.eventually_lt_const hy] with z hz
    exact hs z hz
  rw [he.fderiv_eq]
  change fderiv ℝ (Function.const (Point d) (0 : ℝ)) y = 0
  rw [fderiv_const]
  rfl

theorem PhysicalSupported.lower_square_bounds {ε : ℝ≥0} {t C H c : ℝ} {N : ℕ}
    {f b : Point d → ℝ} (hs : PhysicalSupported ε t f)
    (hl : PhysicalLowerSupported b H f) (hb : Continuous b)
    (hC : 0 ≤ C) (hc : PhysicalPolynomialControl ε t N C f)
    (hce : 0 ≤ c) (e : Point d) (he : ‖e‖ = 1) (ξ : Point d) :
    physicalRealSymbol f ξ ^ 2 ≤ C ^ 2 *
      {ξ | H ≤ b (physicalMomentum ξ)}.indicator (fullFrequencyWeight ε (2 * N) c t e) ξ ∧
    (fderiv ℝ f (physicalMomentum ξ) e) ^ 2 ≤ C ^ 2 *
      {ξ | H ≤ b (physicalMomentum ξ)}.indicator (fullFrequencyWeight ε (2 * N) c t e) ξ := by
  by_cases hx : H ≤ b (physicalMomentum ξ)
  · rw [indicator_of_mem hx]
    have hw := mul_le_mul_of_nonneg_left (fullFrequencyWeight_zero_le ε (2 * N) hce t e ξ)
      (sq_nonneg C)
    exact ⟨((hs.square_bounds hC hc e he ξ).1).trans hw,
      ((hs.square_bounds hC hc e he ξ).2).trans hw⟩
  · have hz := hl _ (lt_of_not_ge hx)
    have hd := hl.fderiv_zero hb _ (lt_of_not_ge hx)
    rw [indicator_of_notMem hx, physicalRealSymbol, hz, hd]
    simp

theorem PhysicalSupported.normalized_lower_squares_le (hd : 4 ≤ d)
    {ε : ℝ≥0} {t C H c M : ℝ} {N : ℕ} {f b : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f)
    (hl : PhysicalLowerSupported b H f) (hb : Continuous b)
    (hC : 0 ≤ C) (hc : PhysicalPolynomialControl ε t N C f) (hce : 0 ≤ c)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1)
    (hm : (∫ ξ : Point d,
      {ξ | H ≤ b (physicalMomentum ξ)}.indicator (fullFrequencyWeight ε (2 * N) c t e) ξ) /
        weyl d 1 ((d : ℝ) / 2) ≤ M) :
    ((∫ ξ : Point d, physicalRealSymbol f ξ ^ 2) / weyl d 1 ((d : ℝ) / 2) ≤ C ^ 2 * M) ∧
    ((∫ ξ : Point d, (fderiv ℝ f (physicalMomentum ξ) e) ^ 2) /
      weyl d 1 ((d : ℝ) / 2) ≤ C ^ 2 * M) := by
  obtain ⟨hi, hD⟩ := hs.integrable_squares hf hC hc hp e he
  have hset : MeasurableSet {ξ : Point d | H ≤ b (physicalMomentum ξ)} :=
    measurableSet_le measurable_const
      (hb.comp (show Continuous (physicalMomentum (d := d)) from
        (by unfold physicalMomentum; fun_prop))).measurable
  have henv := ((integrable_fullFrequencyWeight ε (2 * N) c t hp e).indicator hset).const_mul
    (C ^ 2)
  have hv := integral_mono hi henv (fun ξ => (hs.lower_square_bounds hl hb hC hc hce e he ξ).1)
  have hd' := integral_mono hD henv (fun ξ => (hs.lower_square_bounds hl hb hC hc hce e he ξ).2)
  rw [integral_const_mul] at hv hd'
  have hW : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hM := mul_le_mul_of_nonneg_left hm (sq_nonneg C)
  constructor
  · exact ((div_le_div_of_nonneg_right hv hW.le).trans_eq
      (by rw [mul_div_assoc])).trans hM
  · exact ((div_le_div_of_nonneg_right hd' hW.le).trans_eq
      (by rw [mul_div_assoc])).trans hM

theorem PhysicalSupported.normalized_highX_squares_le (hd : 4 ≤ d)
    {ε : ℝ≥0} {t T C H : ℝ} {N : ℕ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f)
    (hl : PhysicalLowerSupported (physicalXSymbol ε ((d : ℝ) / 2) t) H f)
    (hC : 0 ≤ C) (hc : PhysicalPolynomialControl ε t N C f)
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    ((∫ ξ : Point d, physicalRealSymbol f ξ ^ 2) / weyl d 1 ((d : ℝ) / 2) ≤
      Real.exp (-fullWeightExponent ε * H / 2) * supportedPolynomialMassBound ε N C T) ∧
    ((∫ ξ : Point d, (fderiv ℝ f (physicalMomentum ξ) e) ^ 2) /
      weyl d 1 ((d : ℝ) / 2) ≤
        Real.exp (-fullWeightExponent ε * H / 2) * supportedPolynomialMassBound ε N C T) := by
  have hm := normalized_fullFrequencyHighX_le hd ε (2 * N) ht htT hp e he H
  have hset : {ξ : Point d | H ≤ physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ)} =
      {ξ | H ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ} := by
    ext ξ
    simp only [mem_ofPred_eq]
    rw [physicalXSymbol_physicalMomentum]
  have h := hs.normalized_lower_squares_le
    (c := fullWeightExponent ε / 2)
    (M := Real.exp (-fullWeightExponent ε * H / 2) *
      fullRadialMassBound ε (2 * N) (fullWeightExponent ε) (fullWeightExponent ε) T
        (fullWeightExponent ε)) hd hf hl
    (contDiff_physicalXSymbol ε _ t (n := ⊤)).continuous hC hc
    (div_nonneg (fullWeightExponent_pos ε).le (by norm_num)) hp e he
    (by rw [hset]; exact hm)
  constructor
  · exact h.1.trans_eq (by unfold supportedPolynomialMassBound; ring)
  · exact h.2.trans_eq (by unfold supportedPolynomialMassBound; ring)

theorem physicalRegularization_physicalMomentum (ε : ℝ≥0) (ξ : Point d) :
    physicalRegularization ε (physicalMomentum ξ) = regularization ε ξ := by
  rw [physicalRegularization, momentumToFrequency_physicalMomentum]

theorem PhysicalSupported.normalized_highG_squares_le (hd : 4 ≤ d)
    {ε : ℝ≥0} {t T C H : ℝ} {N : ℕ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f)
    (hl : PhysicalLowerSupported (physicalRegularization ε) H f) (hH : 0 ≤ H)
    (hC : 0 ≤ C) (hc : PhysicalPolynomialControl ε t N C f)
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    ((∫ ξ : Point d, physicalRealSymbol f ξ ^ 2) / weyl d 1 ((d : ℝ) / 2) ≤
      Real.exp (-fullWeightExponent ε * H ^ 2 / 2) * supportedPolynomialMassBound ε N C T) ∧
    ((∫ ξ : Point d, (fderiv ℝ f (physicalMomentum ξ) e) ^ 2) /
      weyl d 1 ((d : ℝ) / 2) ≤
        Real.exp (-fullWeightExponent ε * H ^ 2 / 2) * supportedPolynomialMassBound ε N C T) := by
  have hm := normalized_fullFrequencyHighG_le hd ε (2 * N) ht htT hp e he hH
  have hset : {ξ : Point d | H ≤ physicalRegularization ε (physicalMomentum ξ)} =
      {ξ | H ≤ regularization ε ξ} := by
    ext ξ
    simp only [mem_ofPred_eq]
    rw [physicalRegularization_physicalMomentum]
  have h := hs.normalized_lower_squares_le
    (c := fullWeightExponent ε / 2)
    (M := Real.exp (-fullWeightExponent ε * H ^ 2 / 2) *
      fullRadialMassBound ε (2 * N) (fullWeightExponent ε) (fullWeightExponent ε) T
        (fullWeightExponent ε)) hd hf hl
    (contDiff_physicalRegularization ε (n := ⊤)).continuous hC hc
    (div_nonneg (fullWeightExponent_pos ε).le (by norm_num)) hp e he
    (by rw [hset]; exact hm)
  constructor
  · exact h.1.trans_eq (by unfold supportedPolynomialMassBound; ring)
  · exact h.2.trans_eq (by unfold supportedPolynomialMassBound; ring)

theorem PhysicalSupported.commutator_highX_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {ε : ℝ≥0} {t T C H : ℝ} {N : ℕ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f)
    (hl : PhysicalLowerSupported (physicalXSymbol ε ((d : ℝ) / 2) t) H f)
    (hC : 0 ≤ C) (hc : PhysicalPolynomialControl ε t N C f)
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) :
    hilbertSchmidtSq (positionCommutator Ω (supportedPolynomialBoundedSymbol hf hs)) ≤
      ENNReal.ofReal (Real.exp (-fullWeightExponent ε * H / 2) *
        ((6 + 4 / tailHeatDeficit 1) * supportedPolynomialMassBound ε N C T) *
          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4)) := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hnon : 0 ≤ Real.exp (-fullWeightExponent ε * H / 2) *
      supportedPolynomialMassBound ε N C T :=
    mul_nonneg (Real.exp_pos _).le (supportedPolynomialMassBound_nonneg ε N C T)
  have h := physicalRealSymbolCommutator_heat_le Ω hfinite hpos (by omega) hf
    (hs.integrable_squares hf hC hc hp e he).1 (supportedPolynomialBoundedSymbol hf hs)
    (fun _ => rfl) hnon hnon
    (hs.normalized_highX_squares_le hd hf hl hC hc ht htT hp e he).1
    (fun e he => ⟨(hs.integrable_squares hf hC hc hp e he).2,
      (hs.normalized_highX_squares_le hd hf hl hC hc ht htT hp e he).2⟩)
  exact h.trans_eq (by congr 1; ring)

theorem PhysicalSupported.commutator_highG_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {ε : ℝ≥0} {t T C H : ℝ} {N : ℕ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f)
    (hl : PhysicalLowerSupported (physicalRegularization ε) H f) (hH : 0 ≤ H)
    (hC : 0 ≤ C) (hc : PhysicalPolynomialControl ε t N C f)
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) :
    hilbertSchmidtSq (positionCommutator Ω (supportedPolynomialBoundedSymbol hf hs)) ≤
      ENNReal.ofReal (Real.exp (-fullWeightExponent ε * H ^ 2 / 2) *
        ((6 + 4 / tailHeatDeficit 1) * supportedPolynomialMassBound ε N C T) *
          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4)) := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hnon : 0 ≤ Real.exp (-fullWeightExponent ε * H ^ 2 / 2) *
      supportedPolynomialMassBound ε N C T :=
    mul_nonneg (Real.exp_pos _).le (supportedPolynomialMassBound_nonneg ε N C T)
  have h := physicalRealSymbolCommutator_heat_le Ω hfinite hpos (by omega) hf
    (hs.integrable_squares hf hC hc hp e he).1 (supportedPolynomialBoundedSymbol hf hs)
    (fun _ => rfl) hnon hnon
    (hs.normalized_highG_squares_le hd hf hl hH hC hc ht htT hp e he).1
    (fun e he => ⟨(hs.integrable_squares hf hC hc hp e he).2,
      (hs.normalized_highG_squares_le hd hf hl hH hC hc ht htT hp e he).2⟩)
  exact h.trans_eq (by congr 1; ring)

end HighDimensionalNeumannPolya
