module

public import HighDimensionalNeumannPolya.SourceLayerSquaredMass

/-!
The actual two-layer overlap retains Gaussian displacement decay, the
largest layer index, and the largest angular support restriction, even
when these last two restrictions occur at different endpoints.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem exponential_three_restrictions {x K a b c : ℝ}
    (hx : 0 ≤ x) (hK : 0 ≤ K)
    (ha : x ≤ K * Real.exp a) (hb : x ≤ K * Real.exp b)
    (hc : x ≤ K * Real.exp c) :
    x ≤ K * Real.exp (a / 4 + b / 4 + c / 2) := by
  exact (le_exponential_geometric_mean hx hK
    (le_exponential_geometric_mean hx hK ha hb) hc).trans_eq (by congr 2; ring)

theorem uniform_complex_source_layer_overlap (ε : ℝ≥0) {T : ℝ}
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
                        Integrable (sourceEndpointOverlap
                          (physicalComplexSourceLayerPiece ε t n f)
                          (physicalComplexSourceLayerPiece ε t m g) v) ∧
                        ((∫ ξ : Point d, sourceEndpointOverlap
                          (physicalComplexSourceLayerPiece ε t n f)
                          (physicalComplexSourceLayerPiece ε t m g) v ξ) /
                            weyl d 1 ((d : ℝ) / 2) ≤
                          C ^ 2 * D ^ 2 * ((n : ℝ) + 3) ^ (2 * N) *
                            ((m : ℝ) + 3) ^ (2 * M) * K *
                              Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 64 -
                                fullWeightExponent ε * (max n m : ℕ) / 4 -
                                  (max s.card u.card : ℕ) / 64)) := by
  obtain ⟨K₀, D₀, h₀⟩ := uniform_frozenIntersection ε
    (show 0 ≤ T + 1 by linarith only [hT])
  obtain ⟨K₁, hK₁, D₁, hD₁, h₁⟩ := uniform_complex_source_layer_squared_mass ε hT N
  obtain ⟨K₂, hK₂, D₂, hD₂, h₂⟩ := uniform_complex_source_layer_squared_mass ε hT M
  obtain ⟨D₃, hD₃⟩ := exists_nat_ge (4 * (T + 1 + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  let K := max K₀ 0 + K₁ + K₂
  have hK : 0 ≤ K := add_nonneg (add_nonneg (le_max_right _ _) hK₁) hK₂
  have hK₀ : K₀ ≤ K := by
    dsimp only [K]
    linarith only [le_max_left K₀ 0, hK₁, hK₂]
  have hK₁' : K₁ ≤ K := by
    dsimp only [K]
    linarith only [le_max_right K₀ 0, hK₂]
  have hK₂' : K₂ ≤ K := by
    dsimp only [K]
    linarith only [le_max_right K₀ 0, hK₁]
  refine ⟨K, hK, max D₀ (max D₁ (max D₂ D₃)), ?_, ?_⟩
  · exact hD₁.trans ((le_max_left D₁ _).trans (le_max_right D₀ _))
  intro d hd t ht htT C D hC hD f g hsf hsg hf hg hfc hgc s u hbs hbu n m v
  have hd₀ : D₀ ≤ d := (le_max_left D₀ _).trans hd
  have hd₁ : D₁ ≤ d := ((le_max_left D₁ _).trans (le_max_right D₀ _)).trans hd
  have hd₂ : D₂ ≤ d :=
    ((le_max_left D₂ D₃).trans ((le_max_right D₁ _).trans (le_max_right D₀ _))).trans hd
  have hd₃ : (D₃ : ℝ) ≤ d := by
    exact_mod_cast
      ((le_max_right D₂ D₃).trans ((le_max_right D₁ _).trans (le_max_right D₀ _))).trans hd
  have hd4 : 4 ≤ d := hD₁.trans hd₁
  have hp : 2 * (|t + 1 + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 1 + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD₃, hd₃, htT]
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  let a := physicalComplexSourceLayerPiece ε t n f
  let b := physicalComplexSourceLayerPiece ε t m g
  have haf : ContDiff ℝ 1 a := contDiff_physicalComplexSourceLayerPiece t n hf
  have hbf : ContDiff ℝ 1 b := contDiff_physicalComplexSourceLayerPiece t m hg
  obtain ⟨hai, ham⟩ := h₁ d hd₁ t ht htT C hC f hsf hf hfc s hbs n
  obtain ⟨hbi, hbm⟩ := h₂ d hd₂ t ht htT D hD g hsg hg hgc u hbu m
  let P : ℝ := ((n : ℝ) + 3) ^ N
  let Q : ℝ := ((m : ℝ) + 3) ^ M
  have hP : 1 ≤ P := one_le_pow₀ (show (1 : ℝ) ≤ (n : ℝ) + 3 by
    have hn := Nat.cast_nonneg (α := ℝ) n
    linarith only [hn])
  have hQ : 1 ≤ Q := one_le_pow₀ (show (1 : ℝ) ≤ (m : ℝ) + 3 by
    have hm := Nat.cast_nonneg (α := ℝ) m
    linarith only [hm])
  have hP0 : 0 ≤ P := (by norm_num : (0 : ℝ) ≤ 1).trans hP
  have hQ0 : 0 ≤ Q := (by norm_num : (0 : ℝ) ≤ 1).trans hQ
  have hA : ∀ ξ, ‖a (physicalMomentum ξ)‖ ≤ C * P :=
    physicalComplexSourceLayerPiece_norm_le (by omega) hsf hfc hC n
  have hB : ∀ ξ, ‖b (physicalMomentum ξ)‖ ≤ D * Q :=
    physicalComplexSourceLayerPiece_norm_le (by omega) hsg hgc hD m
  have hAi : 0 ≤ C * P := mul_nonneg hC hP0
  have hBi : 0 ≤ D * Q := mul_nonneg hD hQ0
  have hov := integrable_sourceEndpointOverlap haf.continuous hbf.continuous hai hBi hB v
  refine ⟨hov, ?_⟩
  let J : ℝ := C ^ 2 * D ^ 2 * P ^ 2 * Q ^ 2
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let x : ℝ := (∫ ξ, sourceEndpointOverlap a b v ξ) / weyl d 1 ((d : ℝ) / 2)
  have hx : 0 ≤ x :=
    div_nonneg (integral_nonneg (sourceEndpointOverlap_nonneg a b v)) hw.le
  have hG : x ≤ J * K * Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 16) := by
    have hI := (h₀ d hd₀ (t + 1) (by positivity) (add_le_add htT (le_refl 1)) v).trans
      (mul_le_mul_of_nonneg_right hK₀ (Real.exp_pos _).le)
    have h := normalized_sourceEndpointOverlap_le_intersection haf.continuous hbf.continuous
      (hsf.layerPiece n) (hsg.layerPiece m) hai hAi hBi hA hB hp hw.le v
    exact (h.trans (mul_le_mul_of_nonneg_left hI
      (mul_nonneg (sq_nonneg (C * P)) (sq_nonneg (D * Q))))).trans_eq (by
        dsimp only [J]
        ring)
  have hleftK : (D * Q) ^ 2 * C ^ 2 * K₁ ≤ J * K := by
    have hPK : K₁ ≤ P ^ 2 * K :=
      hK₁'.trans (le_mul_of_one_le_left hK (one_le_pow₀ hP))
    calc
      _ = (C ^ 2 * D ^ 2 * Q ^ 2) * K₁ := by ring
      _ ≤ (C ^ 2 * D ^ 2 * Q ^ 2) * (P ^ 2 * K) :=
        mul_le_mul_of_nonneg_left hPK (by positivity)
      _ = J * K := by dsimp only [J]; ring
  have hrightK : (C * P) ^ 2 * D ^ 2 * K₂ ≤ J * K := by
    have hQK : K₂ ≤ Q ^ 2 * K :=
      hK₂'.trans (le_mul_of_one_le_left hK (one_le_pow₀ hQ))
    calc
      _ = (C ^ 2 * D ^ 2 * P ^ 2) * K₂ := by ring
      _ ≤ (C ^ 2 * D ^ 2 * P ^ 2) * (Q ^ 2 * K) :=
        mul_le_mul_of_nonneg_left hQK (by positivity)
      _ = J * K := by dsimp only [J]; ring
  have hleft : x ≤ J * K * Real.exp (-fullWeightExponent ε * (n : ℝ) -
      (s.card : ℝ) / 32) := by
    have h := div_le_div_of_nonneg_right
      (integral_sourceEndpointOverlap_le_left haf.continuous hbf.continuous hai hBi hB v) hw.le
    rw [mul_div_assoc] at h
    calc
      x ≤ (D * Q) ^ 2 * (C ^ 2 * K₁ *
          Real.exp (-fullWeightExponent ε * (n : ℝ) - (s.card : ℝ) / 32)) :=
        h.trans (mul_le_mul_of_nonneg_left ham (sq_nonneg (D * Q)))
      _ = ((D * Q) ^ 2 * C ^ 2 * K₁) *
          Real.exp (-fullWeightExponent ε * (n : ℝ) - (s.card : ℝ) / 32) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hleftK (Real.exp_pos _).le
  have hright : x ≤ J * K * Real.exp (-fullWeightExponent ε * (m : ℝ) -
      (u.card : ℝ) / 32) := by
    have h := div_le_div_of_nonneg_right
      (integral_sourceEndpointOverlap_le_right haf.continuous hbf.continuous hbi hAi hA v) hw.le
    rw [mul_div_assoc] at h
    calc
      x ≤ (C * P) ^ 2 * (D ^ 2 * K₂ *
          Real.exp (-fullWeightExponent ε * (m : ℝ) - (u.card : ℝ) / 32)) :=
        h.trans (mul_le_mul_of_nonneg_left hbm (sq_nonneg (C * P)))
      _ = ((C * P) ^ 2 * D ^ 2 * K₂) *
          Real.exp (-fullWeightExponent ε * (m : ℝ) - (u.card : ℝ) / 32) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrightK (Real.exp_pos _).le
  have hlayer : x ≤ J * K * Real.exp (-fullWeightExponent ε * (max n m : ℕ)) := by
    by_cases hnm : n ≤ m
    · rw [max_eq_right hnm]
      exact hright.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by have hu := Nat.cast_nonneg (α := ℝ) u.card; linarith only [hu])) (mul_nonneg hJ hK))
    · rw [max_eq_left (le_of_not_ge hnm)]
      exact hleft.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by have hs := Nat.cast_nonneg (α := ℝ) s.card; linarith only [hs])) (mul_nonneg hJ hK))
  have hangular : x ≤ J * K * Real.exp (-(max s.card u.card : ℕ) / 32) := by
    by_cases hsu : s.card ≤ u.card
    · rw [max_eq_right hsu]
      exact hright.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hm := mul_nonneg (fullWeightExponent_pos ε).le (Nat.cast_nonneg (α := ℝ) m)
        linarith only [hm])) (mul_nonneg hJ hK))
    · rw [max_eq_left (le_of_not_ge hsu)]
      exact hleft.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hn := mul_nonneg (fullWeightExponent_pos ε).le (Nat.cast_nonneg (α := ℝ) n)
        linarith only [hn])) (mul_nonneg hJ hK))
  have h := exponential_three_restrictions hx (mul_nonneg hJ hK) hG hlayer hangular
  exact h.trans_eq (by
    dsimp only [J, P, Q]
    rw [← pow_mul, ← pow_mul]
    congr 1
    · rw [Nat.mul_comm N 2, Nat.mul_comm M 2]
    · congr 1
      ring)

end HighDimensionalNeumannPolya
