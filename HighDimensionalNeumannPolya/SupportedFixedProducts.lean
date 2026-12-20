module

public import HighDimensionalNeumannPolya.PhysicalPolynomialProducts

/-!
All literal X^m k^n D⁻ʲ products with n ≥ 1. Their derivatives retain
the source support, and their squared moments and position commutators
are controlled by constants independent of dimension and domain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def PhysicalSupported (ε : ℝ≥0) (t : ℝ) (f : Point d → ℝ) : Prop :=
  ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y < 0 → f y = 0

theorem PhysicalSupported.fderiv_zero {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hs : PhysicalSupported ε t f) (y : Point d)
    (hy : physicalXSymbol ε ((d : ℝ) / 2) t y < 0) :
    fderiv ℝ f y = 0 := by
  have hc : ContinuousAt (physicalXSymbol ε ((d : ℝ) / 2) t) y :=
    (contDiff_physicalXSymbol ε ((d : ℝ) / 2) t (n := ⊤)).continuous.continuousAt
  have he : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hc.eventually_lt_const hy] with z hz
    exact hs z hz
  rw [he.fderiv_eq]
  change fderiv ℝ (Function.const (Point d) (0 : ℝ)) y = 0
  rw [fderiv_const]
  rfl

theorem PhysicalSupported.square_bounds {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hs : PhysicalSupported ε t f) (_hC : 0 ≤ C)
    (hc : PhysicalPolynomialControl ε t N C f)
    (e : Point d) (he : ‖e‖ = 1) (ξ : Point d) :
    physicalRealSymbol f ξ ^ 2 ≤ C ^ 2 * fullFrequencyWeight ε (2 * N) 0 t e ξ ∧
      (fderiv ℝ f (physicalMomentum ξ) e) ^ 2 ≤
        C ^ 2 * fullFrequencyWeight ε (2 * N) 0 t e ξ := by
  by_cases hx : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · obtain ⟨hv, hd⟩ := hc e he ξ hx
    have hB := pow_nonneg (endpointPolynomialBase_nonneg ε e ξ) N
    have hv₂ := pow_le_pow_left₀ (abs_nonneg _) hv 2
    have hd₂ := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [fullFrequencyWeight_zero_on_support ε (2 * N) t e ξ hx]
    constructor
    · simpa only [physicalRealSymbol, sq_abs, mul_pow, ← pow_mul, Nat.mul_comm] using hv₂
    · simpa only [sq_abs, mul_pow, ← pow_mul, Nat.mul_comm] using hd₂
  · have hx' : physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) < 0 := by
      rw [physicalXSymbol_physicalMomentum]
      exact lt_of_not_ge hx
    rw [physicalRealSymbol, hs _ hx', hs.fderiv_zero _ hx']
    constructor <;> simp only [zero_pow (by decide : 2 ≠ 0), zero_apply] <;>
      exact mul_nonneg (sq_nonneg _) (fullFrequencyWeight_nonneg ε (2 * N) 0 t e ξ)

def supportedPolynomialMassBound (ε : ℝ≥0) (N : ℕ) (C T : ℝ) : ℝ :=
  C ^ 2 * fullRadialMassBound ε (2 * N) (fullWeightExponent ε) (fullWeightExponent ε)
    T (fullWeightExponent ε)

theorem supportedPolynomialMassBound_nonneg (ε : ℝ≥0) (N : ℕ) (C T : ℝ) :
    0 ≤ supportedPolynomialMassBound ε N C T :=
  mul_nonneg (sq_nonneg _) (fullRadialMassBound_nonneg ε (2 * N)
    (fullWeightExponent_pos ε) _ _ _)

theorem PhysicalSupported.integrable_squares {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f)
    (hC : 0 ≤ C) (hc : PhysicalPolynomialControl ε t N C f)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    Integrable (fun ξ => physicalRealSymbol f ξ ^ 2) ∧
      Integrable (fun ξ => (fderiv ℝ f (physicalMomentum ξ) e) ^ 2) := by
  have henv := (integrable_fullFrequencyWeight ε (2 * N) 0 t hp e).const_mul (C ^ 2)
  constructor
  · apply henv.mono'
    · exact ((contDiff_physicalRealSymbol hf).continuous.pow 2).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (hs.square_bounds hC hc e he ξ).1
  · apply henv.mono'
    · have hcont : Continuous (fun ξ => fderiv ℝ f (physicalMomentum ξ) e) :=
        ((hf.continuous_fderiv (by norm_num)).comp
          (show Continuous (physicalMomentum (d := d)) from
            (by unfold physicalMomentum; fun_prop))).clm_apply continuous_const
      exact (hcont.pow 2).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (hs.square_bounds hC hc e he ξ).2

theorem PhysicalSupported.normalized_squares_le (hd : 4 ≤ d)
    {ε : ℝ≥0} {t T C : ℝ} {N : ℕ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f)
    (hC : 0 ≤ C) (hc : PhysicalPolynomialControl ε t N C f)
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    ((∫ ξ : Point d, physicalRealSymbol f ξ ^ 2) / weyl d 1 ((d : ℝ) / 2) ≤
      supportedPolynomialMassBound ε N C T) ∧
    ((∫ ξ : Point d, (fderiv ℝ f (physicalMomentum ξ) e) ^ 2) /
      weyl d 1 ((d : ℝ) / 2) ≤ supportedPolynomialMassBound ε N C T) := by
  obtain ⟨hi, hD⟩ := hs.integrable_squares hf hC hc hp e he
  have henv := (integrable_fullFrequencyWeight ε (2 * N) 0 t hp e).const_mul (C ^ 2)
  have hv := integral_mono hi henv (fun ξ => (hs.square_bounds hC hc e he ξ).1)
  have hd' := integral_mono hD henv (fun ξ => (hs.square_bounds hC hc e he ξ).2)
  rw [integral_const_mul] at hv hd'
  have hW : 0 < weyl d 1 ((d : ℝ) / 2) := weyl_pos d (by norm_num)
    (by positivity : (0 : ℝ) < d / 2)
  have hb := mul_le_mul_of_nonneg_left
    (normalized_fullFrequencyWeight_zero_le hd ε (2 * N) ht htT hp e he) (sq_nonneg C)
  constructor
  · exact ((div_le_div_of_nonneg_right hv hW.le).trans_eq
      (by rw [mul_div_assoc])).trans hb
  · exact ((div_le_div_of_nonneg_right hd' hW.le).trans_eq
      (by rw [mul_div_assoc])).trans hb

theorem PhysicalSupported.exists_bound {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ, |physicalRealSymbol f ξ| ≤ M := by
  have hc := (contDiff_physicalRealSymbol hf).continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Point d)
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ)).bddAbove_image hc.abs.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro ξ
  by_cases hξ : ‖ξ‖ ≤ frozenFrequencyRadius ε ((d : ℝ) / 2) t
  · exact (hM (mem_image_of_mem _ (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hξ))).trans (le_max_left _ _)
  · have hx := frozenXSymbol_neg_outside ε ((d : ℝ) / 2) t ξ (lt_of_not_ge hξ)
    have hx' : physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) < 0 := by
      rwa [physicalXSymbol_physicalMomentum]
    rw [physicalRealSymbol, hs _ hx', abs_zero]
    exact le_max_right _ _

def supportedPolynomialBoundedSymbol {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f) : BoundedSymbol (Point d) where
  symbol ξ := (physicalRealSymbol f ξ : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (contDiff_physicalRealSymbol hf).continuous.measurable
  bound := ⟨Classical.choose (hs.exists_bound hf), (Classical.choose_spec (hs.exists_bound hf)).1⟩
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Classical.choose_spec (hs.exists_bound hf)).2 ξ

theorem PhysicalSupported.commutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {ε : ℝ≥0} {t T C : ℝ} {N : ℕ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f)
    (hC : 0 ≤ C) (hc : PhysicalPolynomialControl ε t N C f)
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) :
    hilbertSchmidtSq (positionCommutator Ω (supportedPolynomialBoundedSymbol hf hs)) ≤
      ENNReal.ofReal ((6 + 4 / tailHeatDeficit 1) * supportedPolynomialMassBound ε N C T *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4)) := by
  obtain ⟨e, he, hv⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have h := physicalRealSymbolCommutator_heat_le Ω hfinite hpos (by omega) hf
    (hs.integrable_squares hf hC hc hp e he).1
    (supportedPolynomialBoundedSymbol hf hs) (fun _ => rfl)
    (supportedPolynomialMassBound_nonneg ε N C T) (supportedPolynomialMassBound_nonneg ε N C T)
    (hs.normalized_squares_le hd hf hC hc ht htT hp e he).1
    (fun e he => ⟨(hs.integrable_squares hf hC hc hp e he).2,
      (hs.normalized_squares_le hd hf hC hc ht htT hp e he).2⟩)
  exact h.trans_eq (by congr 1; ring)

def physicalFixedProduct (ε : ℝ≥0) (a t l : ℝ) (r : Point d) (m n j : ℕ)
    (y : Point d) : ℝ :=
  physicalXSymbol ε ((d : ℝ) / 2) t y ^ m *
    physicalRootSymbol ε a t y ^ (n + 1) *
      physicalInverseSymbol ε ((d : ℝ) / 2) t l r y ^ j

def fixedProductEnvelopeConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (m n j : ℕ) : ℝ :=
  4 * (2 * (1 + T + (40 * ε + 2))) ^ m *
    (2 * physicalRootEnvelopeConstant ε a ha T) ^ (n + 1) *
      (2 * (δ⁻¹ + inverseSymbolLipschitzBound ε δ)) ^ j

theorem fixedProductEnvelopeConstant_nonneg (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (m n j : ℕ) :
    0 ≤ fixedProductEnvelopeConstant ε a ha δ T m n j := by
  unfold fixedProductEnvelopeConstant
  have hk := physicalRootEnvelopeConstant_nonneg ε ha hT
  have hi := inverseSymbolLipschitzBound_nonneg ε hδ
  positivity

theorem contDiff_physicalFixedProduct (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (m n j : ℕ) :
    ContDiff ℝ 1 (physicalFixedProduct ε a t l r m n j) :=
  (((contDiff_physicalXSymbol ε _ t).pow m).mul
    ((contDiff_physicalRootSymbol ε ha t).pow (n + 1))).mul
      ((contDiff_physicalInverseSymbol ε _ t l ht hl r hr).pow j)

theorem physicalFixedProduct_supported (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (t l : ℝ) (r : Point d) (m n j : ℕ) :
    PhysicalSupported ε t (physicalFixedProduct ε a t l r m n j) := by
  intro y hy
  have hk : physicalRootSymbol ε a t y = 0 :=
    FrozenTrial.cutoffRoot_zero ha (hy.le.trans (by positivity))
  simp only [physicalFixedProduct, hk, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_mul]

theorem physicalFixedProduct_control (hd : 4 ≤ d) (ε : ℝ≥0) {a δ t l T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (m n j : ℕ) :
    PhysicalPolynomialControl ε t (m + (n + 1))
      (fixedProductEnvelopeConstant ε a ha δ T m n j)
        (physicalFixedProduct ε a t l r m n j) := by
  have hT : 0 ≤ T := (hδ.le.trans hδt).trans htT
  have hX : 0 ≤ 1 + T + (40 * (ε : ℝ) + 2) := by positivity
  have hk := physicalRootEnvelopeConstant_nonneg ε ha hT
  have hi : 0 ≤ δ⁻¹ + inverseSymbolLipschitzBound ε δ :=
    add_nonneg (inv_pos.mpr hδ).le (inverseSymbolLipschitzBound_nonneg ε hδ)
  have hcX := (physicalPolynomialControl_X (d := d) ε hT htT).pow
    (contDiff_physicalXSymbol ε _ t) hX m
  have hck := (physicalPolynomialControl_root (d := d) ε ha hT htT).pow
    (contDiff_physicalRootSymbol ε ha t) hk (n + 1)
  have hci := (physicalPolynomialControl_inverse hd ε hδ hδt hl hl2 r hr).pow
    (contDiff_physicalInverseSymbol ε _ t l (hδ.trans_le hδt) hl r hr) hi j
  have hXk := hcX.mul ((contDiff_physicalXSymbol ε _ t).pow m)
    ((contDiff_physicalRootSymbol ε ha t).pow (n + 1))
    (pow_nonneg (by positivity) m) (pow_nonneg (by positivity) (n + 1)) hck
  have h := hXk.mul
    (((contDiff_physicalXSymbol ε _ t).pow m).mul
      ((contDiff_physicalRootSymbol ε ha t).pow (n + 1)))
    ((contDiff_physicalInverseSymbol ε _ t l (hδ.trans_le hδt) hl r hr).pow j)
    (by positivity) (pow_nonneg (by positivity) j) hci
  unfold fixedProductEnvelopeConstant
  convert h using 1 <;> first | rfl | ring

def frozenFixedProductBoundedSymbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (m n j : ℕ) :
    BoundedSymbol (Point d) :=
  supportedPolynomialBoundedSymbol (contDiff_physicalFixedProduct ε ha ht hl r hr m n j)
    (physicalFixedProduct_supported ε ha t l r m n j)

theorem frozenFixedProductBoundedSymbol_symbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (m n j : ℕ) (ξ : Point d) :
    (frozenFixedProductBoundedSymbol ε a ha t l ht hl r hr m n j).symbol ξ =
      (frozenXSymbol ε ((d : ℝ) / 2) t ξ ^ m *
        frozenRootSymbol ε a t ξ ^ (n + 1) *
          frozenInverseSymbol ε ((d : ℝ) / 2) t l r ξ ^ j : ℝ) := by
  change (physicalFixedProduct ε a t l r m n j (physicalMomentum ξ) : ℂ) = _
  rw [physicalFixedProduct, physicalXSymbol_physicalMomentum,
    physicalRootSymbol_physicalMomentum, physicalInverseSymbol_physicalMomentum]

def fixedProductHeatConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (m n j : ℕ) : ℝ :=
  (6 + 4 / tailHeatDeficit 1) * supportedPolynomialMassBound ε (m + (n + 1))
    (fixedProductEnvelopeConstant ε a ha δ T m n j) T

theorem fixedProductHeatConstant_nonneg (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (δ T : ℝ) (m n j : ℕ) : 0 ≤ fixedProductHeatConstant ε a ha δ T m n j :=
  mul_nonneg (add_nonneg (by norm_num)
    (div_nonneg (by norm_num) (tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)).le))
    (supportedPolynomialMassBound_nonneg ε _ _ _)

theorem frozenFixedProductCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ t l T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (m n j : ℕ) :
    hilbertSchmidtSq (positionCommutator Ω
      (frozenFixedProductBoundedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr m n j)) ≤
        ENNReal.ofReal (fixedProductHeatConstant ε a ha δ T m n j *
          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4)) := by
  have hT : 0 ≤ T := (hδ.le.trans hδt).trans htT
  exact PhysicalSupported.commutator_heat_le Ω hfinite hpos hd
    (contDiff_physicalFixedProduct ε ha (hδ.trans_le hδt) hl r hr m n j)
    (physicalFixedProduct_supported ε ha t l r m n j)
    (fixedProductEnvelopeConstant_nonneg ε ha hδ hT m n j)
    (physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr m n j)
    (hδ.le.trans hδt) htT hp

theorem uniform_frozenFixedProductCommutator_heat (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (_hδT : δ ≤ T) (m n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
        ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
          ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            hilbertSchmidtSq (positionCommutator Ω
              (frozenFixedProductBoundedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr m n j)) ≤
                ENNReal.ofReal (C * domainVolume (Ω : Set (Point d)) *
                  weyl d 1 ((d : ℝ) / 2) * normalizedHeatLoss Ω hfinite (1 / 4)) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨fixedProductHeatConstant ε a ha δ T m n j,
    fixedProductHeatConstant_nonneg ε ha δ T m n j, max D 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (hδ.le.trans hδt)]
    linarith only [hD, hDd, htT]
  exact frozenFixedProductCommutator_heat_le Ω hfinite hpos hd4 ε ha hδ hδt htT hl hl2 hp r hr m n j

end HighDimensionalNeumannPolya
