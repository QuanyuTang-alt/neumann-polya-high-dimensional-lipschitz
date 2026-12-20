module

public import HighDimensionalNeumannPolya.ComplexSourceControl

/-!
Literal complex X+g pieces, exact finite decomposition and simultaneous
layer and angular decay of their actual squared integrals.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalComplexSourceLayerPiece (ε : ℝ≥0) (t : ℝ) (n : ℕ)
    (f : Point d → ℂ) (y : Point d) : ℂ :=
  f y * (physicalSmoothLayer ε t n y : ℂ)

theorem contDiff_physicalComplexSourceLayerPiece {ε : ℝ≥0} (t : ℝ) (n : ℕ)
    {f : Point d → ℂ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (physicalComplexSourceLayerPiece ε t n f) :=
  hf.mul (Complex.ofRealCLM.contDiff.comp (contDiff_physicalSmoothLayer ε t n))

theorem ComplexSourcePolynomialControl.layerPiece {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℂ} (hc : ComplexSourcePolynomialControl ε t N C f)
    (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C) (n : ℕ) :
    ComplexSourcePolynomialControl ε t (N + 1) (2 * C * sourceLayerConstant ε)
      (physicalComplexSourceLayerPiece ε t n f) :=
  hc.mul (hf.differentiable (by norm_num))
    (Complex.ofRealCLM.differentiable.comp
      ((contDiff_physicalSmoothLayer ε t n (k := 1)).differentiable (by norm_num)))
    hC (sourceLayerConstant_nonneg ε)
      ((sourcePolynomialControl_smoothLayer ε t n).ofReal
        ((contDiff_physicalSmoothLayer ε t n (k := 1)).differentiable (by norm_num)))

theorem ComplexPhysicalSourceSupported.layerPiece {ε : ℝ≥0} {t : ℝ}
    {f : Point d → ℂ} (hs : ComplexPhysicalSourceSupported ε t f) (n : ℕ) :
    ComplexPhysicalSourceSupported ε t (physicalComplexSourceLayerPiece ε t n f) := by
  intro y hy
  change f y * _ = 0
  rw [hs y hy, zero_mul]

theorem ComplexPhysicalBandSupported.layerPiece {ε : ℝ≥0} {t : ℝ}
    {s : Finset (Fin d)} {f : Point d → ℂ} (hb : ComplexPhysicalBandSupported s f) (n : ℕ) :
    ComplexPhysicalBandSupported s (physicalComplexSourceLayerPiece ε t n f) := by
  intro y hy
  change f y * _ = 0
  rw [hb y hy, zero_mul]

theorem ComplexPhysicalSourceSupported.layerPiece_lowerSupported {ε : ℝ≥0} {t : ℝ}
    {f : Point d → ℂ} (hs : ComplexPhysicalSourceSupported ε t f) (n : ℕ) :
    ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) ((n : ℝ) - 1)
      (physicalComplexSourceLayerPiece ε t n f) := by
  intro y hy
  change f y * (smoothLayer n (physicalLayerCoordinate ε t y) : ℂ) = 0
  cases n with
  | zero =>
    simp only [Nat.cast_zero] at hy
    have hg : 0 ≤ physicalRegularization ε y := regularization_nonneg ε _
    have hx : physicalXSymbol ε ((d : ℝ) / 2) t y < -1 := by
      change physicalXSymbol ε ((d : ℝ) / 2) t y + physicalRegularization ε y <
        (0 : ℝ) - 1 at hy
      linarith only [hy, hg]
    rw [hs y hx, zero_mul]
  | succ n =>
    rw [smoothLayer_succ_zero_below n (by push_cast at hy; linarith only [hy]),
      Complex.ofReal_zero, mul_zero]

theorem physicalComplexSourceLayerPiece_zero_above (ε : ℝ≥0) (t : ℝ) (n : ℕ)
    (f : Point d → ℂ) (y : Point d)
    (hy : (n : ℝ) + 1 ≤ physicalLayerCoordinate ε t y) :
    physicalComplexSourceLayerPiece ε t n f y = 0 := by
  change f y * (smoothLayer n (physicalLayerCoordinate ε t y) : ℂ) = 0
  rw [smoothLayer_zero_above n hy, Complex.ofReal_zero, mul_zero]

theorem physicalComplexSourceLayerPiece_sum (ε : ℝ≥0) (t : ℝ) (K : ℕ)
    (f : Point d → ℂ) (y : Point d) :
    (∑ n ∈ Finset.range (K + 1), physicalComplexSourceLayerPiece ε t n f y) =
      f y * ((1 - Real.smoothTransition (physicalLayerCoordinate ε t y - K) : ℝ) : ℂ) := by
  simp only [physicalComplexSourceLayerPiece, physicalSmoothLayer]
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, smoothLayer_sum]

theorem ComplexPhysicalSourceSupported.exists_finite_layer_decomposition {ε : ℝ≥0} {t : ℝ}
    {f : Point d → ℂ} (hs : ComplexPhysicalSourceSupported ε t f) :
    ∃ K : ℕ, ∀ ξ : Point d,
      (∑ n ∈ Finset.range (K + 1),
        physicalComplexSourceLayerPiece ε t n f (physicalMomentum ξ)) = f (physicalMomentum ξ) := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((d : ℝ) / 2 + t +
    80 * ε * (1 + 2 * Real.pi * frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1)))
  refine ⟨K, ?_⟩
  intro ξ
  rw [physicalComplexSourceLayerPiece_sum]
  by_cases hx : -1 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · have hξ : ‖ξ‖ ≤ frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1) := by
      by_contra hn
      have hneg := frozenXSymbol_neg_outside ε ((d : ℝ) / 2) (t + 1) ξ (lt_of_not_ge hn)
      unfold frozenXSymbol at hx hneg
      linarith only [hx, hneg]
    have hg := regularization_le ε ξ
    have hnorm : ‖physicalMomentum ξ‖ ≤
        2 * Real.pi * frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1) := by
      rw [norm_physicalMomentum]
      exact mul_le_mul_of_nonneg_left hξ (by positivity)
    have hg' := hg.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hnorm)
      (by positivity : 0 ≤ 40 * (ε : ℝ)))
    have hz : physicalLayerCoordinate ε t (physicalMomentum ξ) ≤ K := by
      rw [physicalLayerCoordinate_physicalMomentum, frozenXSymbol]
      nlinarith only [hg', hK, sq_nonneg ‖physicalMomentum ξ‖]
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz)]
    simp only [sub_zero, Complex.ofReal_one, mul_one]
  · have hx' : physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) < -1 := by
      rw [physicalXSymbol_physicalMomentum]
      exact lt_of_not_ge hx
    rw [hs _ hx', zero_mul]

theorem complex_norm_sq_components (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem ComplexPhysicalSourceSupported.integrable_source_squares {ε : ℝ≥0} {t C : ℝ}
    {N : ℕ} {f : Point d → ℂ} (hs : ComplexPhysicalSourceSupported ε t f)
    (hf : ContDiff ℝ 1 f) (hc : ComplexSourcePolynomialControl ε t N C f) (ht : 0 ≤ t)
    (hp : 2 * (|t + 1| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    Integrable (fun ξ => ‖f (physicalMomentum ξ)‖ ^ 2) ∧
      Integrable (fun ξ => ‖fderiv ℝ f (physicalMomentum ξ) e‖ ^ 2) := by
  have hdiff := hf.differentiable (by norm_num)
  have hfre : ContDiff ℝ 1 (fun y => (f y).re) := Complex.reCLM.contDiff.comp hf
  have hfim : ContDiff ℝ 1 (fun y => (f y).im) := Complex.imCLM.contDiff.comp hf
  obtain ⟨hri, hrd⟩ := hs.re.integrable_source_squares hfre (hc.re hdiff) ht hp e he
  obtain ⟨hii, hid⟩ := hs.im.integrable_source_squares hfim (hc.im hdiff) ht hp e he
  constructor
  · apply (hri.add hii).congr
    exact Filter.Eventually.of_forall fun ξ => by
      change (f (physicalMomentum ξ)).re ^ 2 + (f (physicalMomentum ξ)).im ^ 2 =
        ‖f (physicalMomentum ξ)‖ ^ 2
      exact (complex_norm_sq_components _).symm
  · simp_rw [complex_norm_sq_components, ← fderiv_re_apply hdiff, ← fderiv_im_apply hdiff]
    exact hrd.add hid

theorem uniform_complex_source_angular_lower_squares (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∀ C H : ℝ, ∀ f : Point d → ℂ, ComplexPhysicalSourceSupported ε t f → ContDiff ℝ 1 f →
        ComplexSourcePolynomialControl ε t N C f → ∀ s : Finset (Fin d),
          ComplexPhysicalBandSupported s f →
            ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H f →
              ∀ e : Point d, ‖e‖ = 1 →
                ((∫ ξ : Point d, ‖f (physicalMomentum ξ)‖ ^ 2) / weyl d 1 ((d : ℝ) / 2) ≤
                  C ^ 2 * K * Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32)) ∧
                ((∫ ξ : Point d, ‖fderiv ℝ f (physicalMomentum ξ) e‖ ^ 2) /
                  weyl d 1 ((d : ℝ) / 2) ≤
                    C ^ 2 * K * Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32)) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_source_angular_lower_squares ε hT N
  obtain ⟨D', hD'⟩ := exists_nat_ge (4 * (T + 1 + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨2 * K, mul_nonneg (by norm_num) hK, max D D', ?_⟩
  intro d hd t ht htT C H f hs hf hc s hb hl e he
  have hDd : (D' : ℝ) ≤ d := by exact_mod_cast (le_max_right D D').trans hd
  have hp : 2 * (|t + 1| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by linarith only [ht] : 0 ≤ t + 1)]
    linarith only [hD', hDd, htT]
  have hdiff := hf.differentiable (by norm_num)
  have hfre : ContDiff ℝ 1 (fun y => (f y).re) := Complex.reCLM.contDiff.comp hf
  have hfim : ContDiff ℝ 1 (fun y => (f y).im) := Complex.imCLM.contDiff.comp hf
  have hr := hD d ((le_max_left D D').trans hd) t ht htT C H _ hs.re hfre
    (hc.re hdiff) s hb.re hl.re e he
  have hi := hD d ((le_max_left D D').trans hd) t ht htT C H _ hs.im hfim
    (hc.im hdiff) s hb.im hl.im e he
  obtain ⟨hri, hrd⟩ := hs.re.integrable_source_squares hfre (hc.re hdiff) ht hp e he
  obtain ⟨hii, hid⟩ := hs.im.integrable_source_squares hfim (hc.im hdiff) ht hp e he
  constructor
  · simp_rw [complex_norm_sq_components]
    change ((∫ ξ, physicalRealSymbol (fun y => (f y).re) ξ ^ 2 +
      physicalRealSymbol (fun y => (f y).im) ξ ^ 2) / _) ≤ _
    rw [integral_add hri hii, add_div]
    exact (add_le_add hr.1 hi.1).trans_eq (by ring)
  · simp_rw [complex_norm_sq_components, ← fderiv_re_apply hdiff, ← fderiv_im_apply hdiff]
    rw [integral_add hrd hid, add_div]
    exact (add_le_add hr.2 hi.2).trans_eq (by ring)

end HighDimensionalNeumannPolya
