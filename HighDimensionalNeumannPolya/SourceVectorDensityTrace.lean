module

public import HighDimensionalNeumannPolya.SourceDirectionalMoments
public import HighDimensionalNeumannPolya.VectorDensityMomentumTrace
public import HighDimensionalNeumannPolya.SourcePositionOperators

/-!
Uniform dimension-free nuclear estimates for the actual vector-density
gradient commutator between complex source layers. Every directional
and ordinary square-integral premise is discharged from the source
conditions. The spatial coefficient is an arbitrary bounded L¹ vector.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem sqrt_source_layer_pair {C D K W p q : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K) (hW : 0 ≤ W) :
    Real.sqrt (C ^ 2 * K * Real.exp p * W) *
      Real.sqrt (D ^ 2 * K * Real.exp q * W) =
        C * D * K * Real.exp ((p + q) / 2) * W := by
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ C ^ 2 * K * Real.exp p * W),
    Real.sq_sqrt (by positivity : 0 ≤ D ^ 2 * K * Real.exp q * W)]
  have he : Real.exp ((p + q) / 2) ^ 2 = Real.exp p * Real.exp q := by
    rw [pow_two, ← Real.exp_add, show (p + q) / 2 + (p + q) / 2 = p + q by ring,
      Real.exp_add]
  simp only [mul_pow, he]
  ring

theorem uniform_scalar_density_source_layer_traceNorm (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ q : BoundedSymbol (Point d), Integrable q.symbol →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
          ∀ f g : Point d → ℂ,
            ∀ hsf : ComplexPhysicalSourceSupported ε t f,
              ∀ hsg : ComplexPhysicalSourceSupported ε t g,
                ∀ hf : ContDiff ℝ 1 f, ∀ hg : ContDiff ℝ 1 g,
                  ComplexSourcePolynomialControl ε t N C f →
                    ComplexSourcePolynomialControl ε t M D g →
                      ∀ s u : Finset (Fin d),
                        ComplexPhysicalBandSupported s f → ComplexPhysicalBandSupported u g →
                          ∀ n m : ℕ,
                            let l := complexSourceBoundedSymbol
                              (contDiff_physicalComplexSourceLayerPiece t n hf) (hsf.layerPiece n)
                            let r := complexSourceBoundedSymbol
                              (contDiff_physicalComplexSourceLayerPiece t m hg) (hsg.layerPiece m)
                            let A := l.operator volume * fourierConjugateSymbol q * r.operator volume
                            IsTraceClass A ∧ traceNorm A ≤ C * D * K *
                              Real.exp (-fullWeightExponent ε * ((n : ℝ) + m) / 2 -
                                ((s.card : ℝ) + u.card) / 64) *
                                  weyl d 1 ((d : ℝ) / 2) * ∫ x : Point d, ‖q.symbol x‖ := by
  obtain ⟨K₁, hK₁, D₁, hD₁4, h₁⟩ := uniform_complex_source_layer_squared_mass ε hT N
  obtain ⟨K₂, hK₂, D₂, _, h₂⟩ := uniform_complex_source_layer_squared_mass ε hT M
  let K₀ := K₁ + K₂
  have hK₀ : 0 ≤ K₀ := add_nonneg hK₁ hK₂
  refine ⟨K₀, hK₀, max D₁ D₂, hD₁4.trans (le_max_left _ _), ?_⟩
  intro d hd q hq t ht htT C D hC hD f g hsf hsg hf hg hfc hgc s u hs hu n m
  have hd₁ := (le_max_left D₁ D₂).trans hd
  have hd₂ := (le_max_right D₁ D₂).trans hd
  have hd4 : 4 ≤ d := hD₁4.trans hd₁
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  let l := complexSourceBoundedSymbol (contDiff_physicalComplexSourceLayerPiece t n hf)
    (hsf.layerPiece n)
  let r := complexSourceBoundedSymbol (contDiff_physicalComplexSourceLayerPiece t m hg)
    (hsg.layerPiece m)
  let p := -fullWeightExponent ε * (n : ℝ) - (s.card : ℝ) / 32
  let z := -fullWeightExponent ε * (m : ℝ) - (u.card : ℝ) / 32
  have hl := h₁ d hd₁ t ht htT C hC f hsf hf hfc s hs n
  have hr := h₂ d hd₂ t ht htT D hD g hsg hg hgc u hu m
  have hlm : (∫ ξ : Point d, ‖l.symbol ξ‖ ^ 2) ≤
      C ^ 2 * K₀ * Real.exp p * weyl d 1 ((d : ℝ) / 2) := by
    apply ((div_le_iff₀ hw).mp hl.2).trans
    dsimp only [K₀, p]
    gcongr
    exact le_add_of_nonneg_right hK₂
  have hrm : (∫ ξ : Point d, ‖r.symbol ξ‖ ^ 2) ≤
      D ^ 2 * K₀ * Real.exp z * weyl d 1 ((d : ℝ) / 2) := by
    apply ((div_le_iff₀ hw).mp hr.2).trans
    dsimp only [K₀, z]
    gcongr
    exact le_add_of_nonneg_left hK₁
  have h := integrableDensity_actualSandwich_trace_and_norm q l r hq
    ((memLp_two_iff_integrable_sq_norm l.measurable.aestronglyMeasurable).mpr hl.1)
    ((memLp_two_iff_integrable_sq_norm r.measurable.aestronglyMeasurable).mpr hr.1)
  refine ⟨h.1, h.2.2.trans ?_⟩
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (Real.sqrt_le_sqrt hlm) (Real.sqrt_le_sqrt hrm)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (integral_nonneg fun x => norm_nonneg (q.symbol x))).trans_eq
  rw [sqrt_source_layer_pair hC hD hK₀ hw.le]
  dsimp only [p, z]
  rw [show ((-fullWeightExponent ε * (n : ℝ) - (s.card : ℝ) / 32) +
      (-fullWeightExponent ε * (m : ℝ) - (u.card : ℝ) / 32)) / 2 =
        -fullWeightExponent ε * ((n : ℝ) + m) / 2 -
          ((s.card : ℝ) + u.card) / 64 by ring]

theorem uniform_vector_density_source_layer_traceNorm (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ q : BoundedVectorDensity d, Integrable q.value →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
          ∀ f g : Point d → ℂ,
            ∀ hsf : ComplexPhysicalSourceSupported ε t f,
              ∀ hsg : ComplexPhysicalSourceSupported ε t g,
              ∀ hf : ContDiff ℝ 1 f, ∀ hg : ContDiff ℝ 1 g,
                ComplexSourcePolynomialControl ε t N C f →
                  ComplexSourcePolynomialControl ε t M D g →
                    ∀ s u : Finset (Fin d),
                      ComplexPhysicalBandSupported s f → ComplexPhysicalBandSupported u g →
                        ∀ n m : ℕ,
                          let l := complexSourceBoundedSymbol
                            (contDiff_physicalComplexSourceLayerPiece t n hf) (hsf.layerPiece n)
                          let r := complexSourceBoundedSymbol
                            (contDiff_physicalComplexSourceLayerPiece t m hg) (hsg.layerPiece m)
                          IsTraceClass (vectorDensityGradientCommutator q ε (t + 1) l r) ∧
                            traceNorm (vectorDensityGradientCommutator q ε (t + 1) l r) ≤
                              C * D * K *
                                Real.exp (-fullWeightExponent ε * ((n : ℝ) + m) / 2 -
                                  ((s.card : ℝ) + u.card) / 64) *
                                    weyl d 1 ((d : ℝ) / 2) * ∫ x : Point d, ‖q.value x‖ := by
  obtain ⟨K₁, hK₁, D₁, hD₁4, h₁⟩ := uniform_complex_source_layer_squared_mass ε hT N
  obtain ⟨K₂, hK₂, D₂, _, h₂⟩ := uniform_complex_source_layer_squared_mass ε hT M
  obtain ⟨K₃, hK₃, D₃, _, h₃⟩ := uniform_complex_source_layer_all_directional_squares ε hT N
  obtain ⟨K₄, hK₄, D₄, _, h₄⟩ := uniform_complex_source_layer_all_directional_squares ε hT M
  let K₀ := K₁ + K₂ + K₃ + K₄
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hk₁ : K₁ ≤ K₀ := by dsimp only [K₀]; linarith
  have hk₂ : K₂ ≤ K₀ := by dsimp only [K₀]; linarith
  have hk₃ : K₃ ≤ K₀ := by dsimp only [K₀]; linarith
  have hk₄ : K₄ ≤ K₀ := by dsimp only [K₀]; linarith
  refine ⟨2 * K₀, by positivity, max (max D₁ D₂) (max D₃ D₄),
    hD₁4.trans ((le_max_left D₁ D₂).trans (le_max_left _ _)), ?_⟩
  intro d hd q hq t ht htT C D hC hD f g hsf hsg hf hg hfc hgc s u hsfB hsgB n m
  have hd₁ := (le_max_left D₁ D₂).trans ((le_max_left _ _).trans hd)
  have hd₂ := (le_max_right D₁ D₂).trans ((le_max_left _ _).trans hd)
  have hd₃ := (le_max_left D₃ D₄).trans ((le_max_right _ _).trans hd)
  have hd₄ := (le_max_right D₃ D₄).trans ((le_max_right _ _).trans hd)
  have hd4 : 4 ≤ d := hD₁4.trans hd₁
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  let l := complexSourceBoundedSymbol (contDiff_physicalComplexSourceLayerPiece t n hf)
    (hsf.layerPiece n)
  let r := complexSourceBoundedSymbol (contDiff_physicalComplexSourceLayerPiece t m hg)
    (hsg.layerPiece m)
  let p := -fullWeightExponent ε * (n : ℝ) - (s.card : ℝ) / 32
  let z := -fullWeightExponent ε * (m : ℝ) - (u.card : ℝ) / 32
  have hs₁ := h₁ d hd₁ t ht htT C hC f hsf hf hfc s hsfB n
  have hs₂ := h₂ d hd₂ t ht htT D hD g hsg hg hgc u hsgB m
  have hl2 : MemLp l.symbol 2 volume :=
    (memLp_two_iff_integrable_sq_norm l.measurable.aestronglyMeasurable).mpr hs₁.1
  have hr2 : MemLp r.symbol 2 volume :=
    (memLp_two_iff_integrable_sq_norm r.measurable.aestronglyMeasurable).mpr hs₂.1
  have hlm : (∫ ξ : Point d, ‖l.symbol ξ‖ ^ 2) ≤
      C ^ 2 * K₀ * Real.exp p * weyl d 1 ((d : ℝ) / 2) := by
    apply ((div_le_iff₀ hw).mp hs₁.2).trans
    dsimp only [p]
    gcongr
  have hrm : (∫ ξ : Point d, ‖r.symbol ξ‖ ^ 2) ≤
      D ^ 2 * K₀ * Real.exp z * weyl d 1 ((d : ℝ) / 2) := by
    apply ((div_le_iff₀ hw).mp hs₂.2).trans
    dsimp only [z]
    gcongr
  have hld (v : Point d) : (∫ ξ : Point d,
      ‖l.symbol ξ‖ ^ 2 * |⟪physicalMomentum ξ, v⟫_ℝ| ^ 2) ≤
        (C ^ 2 * K₀ * Real.exp p * weyl d 1 ((d : ℝ) / 2)) * ‖v‖ ^ 2 := by
    apply (h₃ d hd₃ t ht htT C hC f hsf hf hfc s hsfB n v).2.trans
    dsimp only [p]
    gcongr
  have hrd (v : Point d) : (∫ ξ : Point d,
      ‖r.symbol ξ‖ ^ 2 * |⟪physicalMomentum ξ, v⟫_ℝ| ^ 2) ≤
        (D ^ 2 * K₀ * Real.exp z * weyl d 1 ((d : ℝ) / 2)) * ‖v‖ ^ 2 := by
    apply (h₄ d hd₄ t ht htT D hD g hsg hg hgc u hsgB m v).2.trans
    dsimp only [z]
    gcongr
  have h := vectorDensityGradientCommutator_traceNorm_le q hq ε (t + 1) l r hl2 hr2
    (complexSourceBoundedSymbol_frozenSupported _ _) (complexSourceBoundedSymbol_frozenSupported _ _)
    (by positivity) (by positivity) hld hrd
  refine ⟨h.1, h.2.trans ?_⟩
  apply (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlm) (Real.sqrt_nonneg _)))
    (integral_nonneg fun x => norm_nonneg (q.value x))).trans_eq
  rw [sqrt_source_layer_pair hC hD hK₀ hw.le, sqrt_source_layer_pair hD hC hK₀ hw.le]
  dsimp only [p, z]
  rw [show ((-fullWeightExponent ε * (n : ℝ) - (s.card : ℝ) / 32) +
      (-fullWeightExponent ε * (m : ℝ) - (u.card : ℝ) / 32)) / 2 =
        -fullWeightExponent ε * ((n : ℝ) + m) / 2 -
          ((s.card : ℝ) + u.card) / 64 by ring,
    show ((-fullWeightExponent ε * (m : ℝ) - (u.card : ℝ) / 32) +
      (-fullWeightExponent ε * (n : ℝ) - (s.card : ℝ) / 32)) / 2 =
        -fullWeightExponent ε * ((n : ℝ) + m) / 2 -
          ((s.card : ℝ) + u.card) / 64 by ring]
  ring

end HighDimensionalNeumannPolya
