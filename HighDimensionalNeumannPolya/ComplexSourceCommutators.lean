module

public import HighDimensionalNeumannPolya.ComplexSourceLayers
public import HighDimensionalNeumannPolya.SourceAngularCommutators

/-!
The genuine L² position commutator of a complex source symbol. Real and
imaginary component commutators give a uniform heat-loss bound with
simultaneous exponential layer and angular decay.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ComplexPhysicalSourceSupported.exists_bound {ε : ℝ≥0} {t : ℝ}
    {f : Point d → ℂ} (hs : ComplexPhysicalSourceSupported ε t f)
    (hf : ContDiff ℝ 1 f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ, ‖f (physicalMomentum ξ)‖ ≤ M := by
  have hfre : ContDiff ℝ 1 (fun y => (f y).re) := Complex.reCLM.contDiff.comp hf
  have hfim : ContDiff ℝ 1 (fun y => (f y).im) := Complex.imCLM.contDiff.comp hf
  obtain ⟨M, hM, hm⟩ := hs.re.shift.exists_bound hfre
  obtain ⟨N, hN, hn⟩ := hs.im.shift.exists_bound hfim
  exact ⟨M + N, add_nonneg hM hN, fun ξ =>
    (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hm ξ) (hn ξ))⟩

def complexSourceBoundedSymbol {ε : ℝ≥0} {t : ℝ} {f : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : ComplexPhysicalSourceSupported ε t f) :
    BoundedSymbol (Point d) where
  symbol ξ := f (physicalMomentum ξ)
  measurable := (hf.continuous.comp (show Continuous (physicalMomentum (d := d)) from
    (by unfold physicalMomentum; fun_prop))).measurable
  bound := ⟨Classical.choose (hs.exists_bound hf), (Classical.choose_spec (hs.exists_bound hf)).1⟩
  norm_le ξ := (Classical.choose_spec (hs.exists_bound hf)).2 ξ

theorem complexSourceBoundedSymbol_operator_components {ε : ℝ≥0} {t : ℝ}
    {f : Point d → ℂ} (hf : ContDiff ℝ 1 f) (hs : ComplexPhysicalSourceSupported ε t f) :
    (complexSourceBoundedSymbol hf hs).operator volume =
      (sourcePolynomialBoundedSymbol (Complex.reCLM.contDiff.comp hf) hs.re).operator volume +
        Complex.I •
          (sourcePolynomialBoundedSymbol (Complex.imCLM.contDiff.comp hf) hs.im).operator volume := by
  let A := sourcePolynomialBoundedSymbol (Complex.reCLM.contDiff.comp hf) hs.re
  let B := sourcePolynomialBoundedSymbol (Complex.imCLM.contDiff.comp hf) hs.im
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [(complexSourceBoundedSymbol hf hs).operator_coeFn volume u,
    A.operator_coeFn volume u, B.operator_coeFn volume u,
    Lp.coeFn_add (A.operator volume u) (Complex.I • B.operator volume u),
    Lp.coeFn_smul Complex.I (B.operator volume u)] with ξ hc ha hb hadd hsmul
  change (complexSourceBoundedSymbol hf hs).operator volume u ξ =
    (A.operator volume u + Complex.I • B.operator volume u) ξ
  rw [hc, hadd]
  change _ = A.operator volume u ξ + (Complex.I • B.operator volume u) ξ
  rw [ha, hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hb]
  change f (physicalMomentum ξ) * u ξ =
    ((f (physicalMomentum ξ)).re : ℂ) * u ξ +
      Complex.I * (((f (physicalMomentum ξ)).im : ℂ) * u ξ)
  calc
    _ = (((f (physicalMomentum ξ)).re : ℂ) +
      ((f (physicalMomentum ξ)).im : ℂ) * Complex.I) * u ξ := by
        rw [Complex.re_add_im]
    _ = _ := by ring

theorem complexSourceCommutator_components (Ω : Opens (Point d)) {ε : ℝ≥0} {t : ℝ}
    {f : Point d → ℂ} (hf : ContDiff ℝ 1 f) (hs : ComplexPhysicalSourceSupported ε t f) :
    positionCommutator Ω (complexSourceBoundedSymbol hf hs) =
      positionCommutator Ω
        (sourcePolynomialBoundedSymbol (Complex.reCLM.contDiff.comp hf) hs.re) +
        Complex.I • positionCommutator Ω
          (sourcePolynomialBoundedSymbol (Complex.imCLM.contDiff.comp hf) hs.im) := by
  simp only [positionCommutator, complexSourceBoundedSymbol_operator_components hf hs,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]
  module

theorem uniform_complex_source_angular_lower_commutator (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C H : ℝ, ∀ f : Point d → ℂ,
            ∀ hs : ComplexPhysicalSourceSupported ε t f, ∀ hf : ContDiff ℝ 1 f,
              ComplexSourcePolynomialControl ε t N C f → ∀ s : Finset (Fin d),
                ComplexPhysicalBandSupported s f →
                  ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H f →
                    hilbertSchmidtSq (positionCommutator Ω (complexSourceBoundedSymbol hf hs)) ≤
                      ENNReal.ofReal (C ^ 2 * K *
                        Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32) *
                          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
                            normalizedHeatLoss Ω hfinite (1 / 4)) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_source_angular_lower_commutator ε hT N
  refine ⟨4 * K, mul_nonneg (by norm_num) hK, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT C H f hs hf hc s hb hl
  have hdiff := hf.differentiable (by norm_num)
  have hr := hD d hd Ω hfinite hpos t ht htT C H _ hs.re
    (Complex.reCLM.contDiff.comp hf) (hc.re hdiff) s hb.re hl.re
  have hi := hD d hd Ω hfinite hpos t ht htT C H _ hs.im
    (Complex.imCLM.contDiff.comp hf) (hc.im hdiff) s hb.im hl.im
  rw [complexSourceCommutator_components Ω hf hs]
  apply (hilbertSchmidtSq_add_le _ _).trans
  rw [hilbertSchmidtSq_smul, Complex.norm_I, one_pow, ENNReal.ofReal_one, one_mul]
  have hbound := mul_le_mul_of_nonneg_left (add_le_add hr hi)
    (by positivity : (0 : ℝ≥0∞) ≤ 2)
  refine hbound.trans_eq ?_
  rw [show C ^ 2 * (4 * K) *
    Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32) *
      domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
        normalizedHeatLoss Ω hfinite (1 / 4) =
    4 * (C ^ 2 * K *
      Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32) *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4)) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num
  ring

theorem uniform_complex_source_layer_commutator (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C : ℝ, 0 ≤ C → ∀ f : Point d → ℂ,
            ∀ hs : ComplexPhysicalSourceSupported ε t f, ∀ hf : ContDiff ℝ 1 f,
              ComplexSourcePolynomialControl ε t N C f → ∀ s : Finset (Fin d),
                ComplexPhysicalBandSupported s f → ∀ n : ℕ,
                  hilbertSchmidtSq (positionCommutator Ω
                    (complexSourceBoundedSymbol (contDiff_physicalComplexSourceLayerPiece t n hf)
                      (hs.layerPiece n))) ≤
                    ENNReal.ofReal (C ^ 2 * K *
                      Real.exp (-(fullWeightExponent ε) * (n : ℝ) - (s.card : ℝ) / 32) *
                        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
                          normalizedHeatLoss Ω hfinite (1 / 4)) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_complex_source_angular_lower_commutator ε hT (N + 1)
  refine ⟨4 * sourceLayerConstant ε ^ 2 * K * Real.exp (fullWeightExponent ε),
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hK) (Real.exp_pos _).le,
    D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT C hC f hs hf hc s hb n
  have h := hD d hd Ω hfinite hpos t ht htT (2 * C * sourceLayerConstant ε) ((n : ℝ) - 1)
    (physicalComplexSourceLayerPiece ε t n f) (hs.layerPiece n)
    (contDiff_physicalComplexSourceLayerPiece t n hf) (hc.layerPiece hf hC n) s
    (hb.layerPiece n) (hs.layerPiece_lowerSupported n)
  convert h using 1
  congr 1
  rw [show -(fullWeightExponent ε) * ((n : ℝ) - 1) - (s.card : ℝ) / 32 =
    fullWeightExponent ε + (-(fullWeightExponent ε) * (n : ℝ) - (s.card : ℝ) / 32) by ring,
    Real.exp_add]
  ring

theorem uniform_complex_source_unrestricted_layer_commutator (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C : ℝ, 0 ≤ C → ∀ f : Point d → ℂ,
            ∀ hs : ComplexPhysicalSourceSupported ε t f, ∀ hf : ContDiff ℝ 1 f,
              ComplexSourcePolynomialControl ε t N C f → ∀ n : ℕ,
                hilbertSchmidtSq (positionCommutator Ω
                  (complexSourceBoundedSymbol (contDiff_physicalComplexSourceLayerPiece t n hf)
                    (hs.layerPiece n))) ≤
                  ENNReal.ofReal (C ^ 2 * K * Real.exp (-(fullWeightExponent ε) * (n : ℝ)) *
                    domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
                      normalizedHeatLoss Ω hfinite (1 / 4)) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_complex_source_layer_commutator ε hT N
  refine ⟨K, hK, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT C hC f hs hf hc n
  have hb : ComplexPhysicalBandSupported (∅ : Finset (Fin d)) f := by
    intro y hy
    exact False.elim (hy (by intro i hi; exact False.elim (Finset.notMem_empty i hi)))
  simpa only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero] using
    hD d hd Ω hfinite hpos t ht htT C hC f hs hf hc ∅ hb n

end HighDimensionalNeumannPolya
