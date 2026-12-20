module

public import HighDimensionalNeumannPolya.FixedProductProfileTrace
public import HighDimensionalNeumannPolya.SupportedFixedProductTails

/-!
Uniform marked estimates for the literal fixed supported products.
The constants precede the domain, damping time, kernel kind and endpoint.
The square norm and single trace retain their different damping powers.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def frozenFixedProductHighXProfile (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ) (τ : ℝ≥0) (hτ : 0 < τ)
    (k : PositionKernelKind) (R : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  supportedProfileOperator Ω hτ
    (contDiff_physicalHighXCutoff t R
      (contDiff_physicalFixedProduct ε ha ht hl r hr m₁ n₁ j₁))
    (contDiff_physicalFixedProduct ε ha ht hl r hr m₂ n₂ j₂)
    ((physicalFixedProduct_supported ε ha t l r m₁ n₁ j₁).highXCutoff R)
    (physicalFixedProduct_supported ε ha t l r m₂ n₂ j₂) k

def frozenFixedProductHighGProfile (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ) (τ : ℝ≥0) (hτ : 0 < τ)
    (k : PositionKernelKind) (G : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  supportedProfileOperator Ω hτ
    (contDiff_physicalHighGCutoff G
      (contDiff_physicalFixedProduct ε ha ht hl r hr m₁ n₁ j₁))
    (contDiff_physicalFixedProduct ε ha ht hl r hr m₂ n₂ j₂)
    ((physicalFixedProduct_supported ε ha t l r m₁ n₁ j₁).highGCutoff G)
    (physicalFixedProduct_supported ε ha t l r m₂ n₂ j₂) k

def fixedProductMarkedProfileSquareConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ) (K : ℝ) (k : PositionKernelKind) : ℝ :=
  (2 * fixedProductEnvelopeConstant ε a ha δ T m₁ n₁ j₁ * K *
    fixedProductEnvelopeConstant ε a ha δ T m₂ n₂ j₂) ^ 2 *
      markedOverlapMassBound ε (2 * ((m₁ + (n₁ + 1) + 1) + (m₂ + (n₂ + 1)))) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 64) (2 * k.degree)

def fixedProductMarkedProfileTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ) (K : ℝ) (k : PositionKernelKind) : ℝ :=
  (2 * fixedProductEnvelopeConstant ε a ha δ T m₁ n₁ j₁ * K *
    fixedProductEnvelopeConstant ε a ha δ T m₂ n₂ j₂) *
      markedOverlapMassBound ε ((m₁ + (n₁ + 1) + 1) + (m₂ + (n₂ + 1))) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 64) k.degree

theorem fixedProductMarkedProfileSquareConstant_nonneg (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (δ T : ℝ) (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ)
    (K : ℝ) (k : PositionKernelKind) :
    0 ≤ fixedProductMarkedProfileSquareConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂ K k :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (markedOverlapMassBound_nonneg ε _ T))
    (displacementGaussianHeatConstant_pos _ _).le

theorem fixedProductMarkedProfileTraceConstant_nonneg (ε : ℝ≥0)
    {a δ T K : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ) (k : PositionKernelKind) :
    0 ≤ fixedProductMarkedProfileTraceConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂ K k := by
  unfold fixedProductMarkedProfileTraceConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num)
      (fixedProductEnvelopeConstant_nonneg ε ha hδ hT m₁ n₁ j₁)) hK)
        (fixedProductEnvelopeConstant_nonneg ε ha hδ hT m₂ n₂ j₂))
          (markedOverlapMassBound_nonneg ε _ T))
            (displacementGaussianHeatConstant_pos _ _).le

def ProfileRelativeHeatBound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (τ : ℝ≥0) (k : PositionKernelKind) (A : FreeL2 d →L[ℂ] FreeL2 d)
    (w C₂ C₁ : ℝ) : Prop :=
  hilbertSchmidtSq A ≤
      ENNReal.ofReal (w * C₂ * k.amplitude τ ^ 2 * relativeHeatMass Ω hfinite) ∧
    IsTraceClass (positionProjection Ω * A) ∧
      ‖operatorTrace (positionProjection Ω * A)‖ ≤
        w * C₁ * k.amplitude τ * relativeHeatMass Ω hfinite

theorem uniform_frozenFixedProductMarkedProfiles (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T)
    (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ) :
    ∃ Cₓ₂ Cg₂ Cₓ₁ Cg₁ : PositionKernelKind → ℝ,
      (∀ k, 0 ≤ Cₓ₂ k ∧ 0 ≤ Cg₂ k ∧ 0 ≤ Cₓ₁ k ∧ 0 ≤ Cg₁ k) ∧
        ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
          ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
            ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
              ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                ∀ τ : ℝ≥0, ∀ hτ : 0 < τ, ∀ k : PositionKernelKind,
                  (∀ R : ℝ, ProfileRelativeHeatBound Ω hfinite τ k
                    (frozenFixedProductHighXProfile Ω ε a ha t l (hδ.trans_le hδt) hl r hr
                      m₁ n₁ j₁ m₂ n₂ j₂ τ hτ k R)
                    (Real.exp (-fullWeightExponent ε * R / 8)) (Cₓ₂ k) (Cₓ₁ k)) ∧
                  (∀ G : ℝ, 0 ≤ G → ProfileRelativeHeatBound Ω hfinite τ k
                    (frozenFixedProductHighGProfile Ω ε a ha t l (hδ.trans_le hδt) hl r hr
                      m₁ n₁ j₁ m₂ n₂ j₂ τ hτ k G)
                    (Real.exp (-fullWeightExponent ε * G ^ 2 / 16)) (Cg₂ k) (Cg₁ k)) := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  have hT : 0 ≤ T := hδ.le.trans hδT
  refine ⟨fixedProductMarkedProfileSquareConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂
      (highXMarkConstant ε T),
    fixedProductMarkedProfileSquareConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂
      (highGMarkConstant ε),
    fixedProductMarkedProfileTraceConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂
      (highXMarkConstant ε T),
    fixedProductMarkedProfileTraceConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂
      (highGMarkConstant ε), ?_, max D₀ 4, ?_⟩
  · intro k
    exact ⟨fixedProductMarkedProfileSquareConstant_nonneg ε a ha δ T
        m₁ n₁ j₁ m₂ n₂ j₂ _ k,
      fixedProductMarkedProfileSquareConstant_nonneg ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂ _ k,
      fixedProductMarkedProfileTraceConstant_nonneg ε ha hδ hT
        (highXMarkConstant_nonneg ε hT) m₁ n₁ j₁ m₂ n₂ j₂ k,
      fixedProductMarkedProfileTraceConstant_nonneg ε ha hδ hT
        (highGMarkConstant_nonneg ε) m₁ n₁ j₁ m₂ n₂ j₂ k⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ k
  have hd4 : 4 ≤ d := (le_max_right D₀ 4).trans hd
  have hDd : (D₀ : ℝ) ≤ d := by exact_mod_cast (le_max_left D₀ 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD₀, hDd, htT]
  have hf := contDiff_physicalFixedProduct ε ha ht hl r hr m₁ n₁ j₁
  have hg := contDiff_physicalFixedProduct ε ha ht hl r hr m₂ n₂ j₂
  have hsf := physicalFixedProduct_supported ε ha t l r m₁ n₁ j₁
  have hsg := physicalFixedProduct_supported ε ha t l r m₂ n₂ j₂
  have hC := fixedProductEnvelopeConstant_nonneg ε ha hδ hT m₁ n₁ j₁
  have hD := fixedProductEnvelopeConstant_nonneg ε ha hδ hT m₂ n₂ j₂
  have hfc := physicalFixedProduct_control hd4 ε ha hδ hδt htT hl hl2 r hr m₁ n₁ j₁
  have hgc := physicalFixedProduct_control hd4 ε ha hδ hδt htT hl hl2 r hr m₂ n₂ j₂
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  constructor
  · intro R
    have hCx : 0 ≤ 2 * fixedProductEnvelopeConstant ε a ha δ T m₁ n₁ j₁ *
        highXMarkConstant ε T :=
      mul_nonneg (mul_nonneg (by norm_num) hC) (highXMarkConstant_nonneg ε hT)
    have hc := hfc.highXCutoff hf hC hT htT R
    have hhs := supportedProfileOperator_highX_heat_le Ω hfinite hpos hd4 hτ
      (contDiff_physicalHighXCutoff t R hf) hg (hsf.highXCutoff R) hsg
      (physicalHighXCutoff_lowerSupported ε t R _) hCx hD hc hgc ht.le htT hp e he k
    have htr := supportedProfile_projection_trace_highX_le Ω hfinite hpos hd4 hτ
      (contDiff_physicalHighXCutoff t R hf) hg (hsf.highXCutoff R) hsg
      (physicalHighXCutoff_lowerSupported ε t R _) hCx hD hc hgc ht.le htT hp e he k
    have hclass := (supportedProfile_projection_trace_kernel Ω hfinite hτ
      (contDiff_physicalHighXCutoff t R hf) hg (hsf.highXCutoff R) hsg k
      (hhs.trans_lt ENNReal.ofReal_lt_top)).1
    refine ⟨?_, hclass, ?_⟩
    · convert hhs using 1 <;>
        first | rfl | (congr 1; dsimp only [fixedProductMarkedProfileSquareConstant,
          relativeHeatMass]; rw [show -fullWeightExponent ε * (R / 2) / 4 =
            -fullWeightExponent ε * R / 8 by ring]; ring)
    · convert htr using 1 <;> try rfl
      dsimp only [fixedProductMarkedProfileTraceConstant]
      rw [show -fullWeightExponent ε * (R / 2) / 4 =
        -fullWeightExponent ε * R / 8 by ring]
      ring
  · intro G hG
    have hCg : 0 ≤ 2 * fixedProductEnvelopeConstant ε a ha δ T m₁ n₁ j₁ *
        highGMarkConstant ε :=
      mul_nonneg (mul_nonneg (by norm_num) hC) (highGMarkConstant_nonneg ε)
    have hc := hfc.highGCutoff hf hC G
    have hhs := supportedProfileOperator_highG_heat_le Ω hfinite hpos hd4 hτ
      (contDiff_physicalHighGCutoff G hf) hg (hsf.highGCutoff G) hsg
      (physicalHighGCutoff_lowerSupported ε G _) (div_nonneg hG (by norm_num))
      hCg hD hc hgc ht.le htT hp e he k
    have htr := supportedProfile_projection_trace_highG_le Ω hfinite hpos hd4 hτ
      (contDiff_physicalHighGCutoff G hf) hg (hsf.highGCutoff G) hsg
      (physicalHighGCutoff_lowerSupported ε G _) (div_nonneg hG (by norm_num))
      hCg hD hc hgc ht.le htT hp e he k
    have hclass := (supportedProfile_projection_trace_kernel Ω hfinite hτ
      (contDiff_physicalHighGCutoff G hf) hg (hsf.highGCutoff G) hsg k
      (hhs.trans_lt ENNReal.ofReal_lt_top)).1
    refine ⟨?_, hclass, ?_⟩
    · convert hhs using 1 <;>
        first | rfl | (congr 1; dsimp only [fixedProductMarkedProfileSquareConstant,
          relativeHeatMass]; rw [show -fullWeightExponent ε * (G / 2) ^ 2 / 4 =
            -fullWeightExponent ε * G ^ 2 / 16 by ring]; ring)
    · convert htr using 1 <;> try rfl
      dsimp only [fixedProductMarkedProfileTraceConstant]
      rw [show -fullWeightExponent ε * (G / 2) ^ 2 / 4 =
        -fullWeightExponent ε * G ^ 2 / 16 by ring]
      ring

end HighDimensionalNeumannPolya
