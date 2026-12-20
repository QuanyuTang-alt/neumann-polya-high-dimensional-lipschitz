module

public import HighDimensionalNeumannPolya.SpatialDensitySandwichBounds

/-!
Ordinary two-endpoint source sandwiches have the same Gaussian
overlap control as the displacement sandwich, at displacement degree
zero. The complete finite layer sum retains a uniform angular rate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem uniform_source_layer_density_sandwich_square (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ q : BoundedSymbol (Point d), Integrable q.symbol →
        (∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x) →
          ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
            ∀ a b : SupportedComplexSourceFactor ε t d,
              a.factor.degree ≤ N → b.factor.degree ≤ M →
                a.factor.bound ≤ C → b.factor.bound ≤ D →
                  ∀ s u : Finset (Fin d),
                    ComplexPhysicalBandSupported s a.factor.value →
                      ComplexPhysicalBandSupported u b.factor.value → ∀ n m : ℕ,
                        let A := (a.layer n).symbol.operator volume *
                          fourierConjugateSymbol q * (b.layer m).symbol.operator volume
                        IsHilbertSchmidt A ∧ hilbertSchmidtSq A ≤ ENNReal.ofReal
                          (C ^ 2 * D ^ 2 * ((n : ℝ) + 3) ^ (2 * N) *
                            ((m : ℝ) + 3) ^ (2 * M) * Q *
                              Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
                                (max s.card u.card : ℕ) / 64) *
                                  weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2) := by
  obtain ⟨K, hK, d₀, hd₀, h₀⟩ := uniform_complex_source_layer_overlap ε hT N M
  let r := fullWeightExponent ε / 64
  have hr : 0 < r := div_pos (fullWeightExponent_pos ε) (by norm_num)
  refine ⟨K * displacementGaussianConstant r 0,
    mul_nonneg hK (displacementGaussianConstant_pos r 0).le, d₀, hd₀, ?_⟩
  intro d hd q hq hreal t ht htT C D hC hD a b ha hb haC hbD s u hs hu n m
  have hac := (a.factor.control.mono_degree a.factor.bound_nonneg ha).mono_bound haC
  have hbc := (b.factor.control.mono_degree b.factor.bound_nonneg hb).mono_bound hbD
  have h := h₀ d hd t ht htT C D hC hD a.factor.value b.factor.value a.source b.source
    a.factor.smooth b.factor.smooth hac hbc s u hs hu n m
  let S := C ^ 2 * D ^ 2 * ((n : ℝ) + 3) ^ (2 * N) *
    ((m : ℝ) + 3) ^ (2 * M) * K *
      Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
        (max s.card u.card : ℕ) / 64)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hm : ∀ v : Point d,
      (∫ ξ, sourceEndpointOverlap (a.layer n).factor.value (b.layer m).factor.value v ξ) /
        weyl d 1 ((d : ℝ) / 2) ≤ S * Real.exp (-r * momentumLength v ^ 2) := by
    intro v
    exact (h v).2.trans_eq (by
      dsimp only [S, r]
      have he : Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 64 -
          fullWeightExponent ε * (max n m : ℕ) / 4 - (max s.card u.card : ℕ) / 64) =
          Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
            (max s.card u.card : ℕ) / 64) *
              Real.exp (-(fullWeightExponent ε / 64) * momentumLength v ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring)
  have hbnd := integrableDensity_sandwich_hilbertSchmidtSq_le q (a.layer n).symbol
    (b.layer m).symbol hq hreal (hd₀.trans hd) (a.layer n).factor.smooth.continuous
    (b.layer m).factor.smooth.continuous (fun _ => rfl) (fun _ => rfl)
    (fun v => (h v).1) hr hS hm
  exact ⟨hbnd.1, hbnd.2.trans_eq (by congr 1; dsimp only [S]; ring)⟩

theorem uniform_source_layer_density_sandwich_exponential (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ q : BoundedSymbol (Point d), Integrable q.symbol →
        (∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x) →
          ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
            ∀ a b : SupportedComplexSourceFactor ε t d,
              a.factor.degree ≤ N → b.factor.degree ≤ M →
                a.factor.bound ≤ C → b.factor.bound ≤ D →
                  ∀ s u : Finset (Fin d),
                    ComplexPhysicalBandSupported s a.factor.value →
                      ComplexPhysicalBandSupported u b.factor.value → ∀ n m : ℕ,
                        let A := (a.layer n).symbol.operator volume *
                          fourierConjugateSymbol q * (b.layer m).symbol.operator volume
                        IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤ C * D * Q *
                          Real.exp (-sourcePositionWordRate ε *
                            ((max n m : ℕ) + (max s.card u.card : ℕ))) *
                              Real.sqrt (weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2) := by
  obtain ⟨K, hK, d₀, hd₀, h₀⟩ := uniform_source_layer_density_sandwich_square ε hT N M
  obtain ⟨P, hP, hp⟩ := sourcePositionLayer_polynomial_gain ε N M
  refine ⟨Real.sqrt K * P, by positivity, d₀, hd₀, ?_⟩
  intro d hd q hq hreal t ht htT C D hC hD a b ha hb haC hbD s u hs hu n m
  have h := h₀ d hd q hq hreal t ht htT C D hC hD a b ha hb haC hbD s u hs hu n m
  have hd4 : 4 ≤ d := hd₀.trans hd
  have hW : 0 ≤ weyl d 1 ((d : ℝ) / 2) :=
    (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le
  have hB : 0 ≤ weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2 :=
    mul_nonneg hW (integral_nonneg fun x => sq_nonneg _)
  have hsq := h.2
  have he : C ^ 2 * D ^ 2 * ((n : ℝ) + 3) ^ (2 * N) *
      ((m : ℝ) + 3) ^ (2 * M) * K =
      (C * D * ((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M) ^ 2 * K := by
    simp only [mul_pow, ← pow_mul, Nat.mul_comm]
  rw [he] at hsq
  have hsq' : hilbertSchmidtSq
      ((a.layer n).symbol.operator volume * fourierConjugateSymbol q *
        (b.layer m).symbol.operator volume) ≤ ENNReal.ofReal
      ((C * D * ((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M) ^ 2 * K *
        Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
          (max s.card u.card : ℕ) / 64) *
            (weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2)) := by
    convert hsq using 1
    congr 1
    ring
  have hn := hilbertSchmidtNorm_le_sqrt_exponential
    (by positivity : 0 ≤ C * D * ((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M) hK hB hsq'
  rw [show (-fullWeightExponent ε * (max n m : ℕ) / 4 -
    (max s.card u.card : ℕ) / 64) / 2 =
      -fullWeightExponent ε * (max n m : ℕ) / 8 -
        (max s.card u.card : ℕ) / 128 by ring] at hn
  refine ⟨h.1, hn.trans ?_⟩
  calc
    _ = (C * D * Real.sqrt K *
      Real.sqrt (weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2)) *
        (((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M *
          Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 -
            (max s.card u.card : ℕ) / 128)) := by ring
    _ ≤ (C * D * Real.sqrt K *
      Real.sqrt (weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2)) *
        (P * Real.exp (-sourcePositionWordRate ε *
          ((max n m : ℕ) + (max s.card u.card : ℕ)))) :=
      mul_le_mul_of_nonneg_left (hp n m _) (by positivity)
    _ = _ := by ring

theorem uniform_source_density_sandwich_exponential (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ q : BoundedSymbol (Point d), Integrable q.symbol →
        (∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x) →
          ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
            ∀ a b : SupportedComplexSourceFactor ε t d,
              a.factor.degree ≤ N → b.factor.degree ≤ M →
                a.factor.bound ≤ C → b.factor.bound ≤ D →
                  ∀ s u : Finset (Fin d),
                    ComplexPhysicalBandSupported s a.factor.value →
                      ComplexPhysicalBandSupported u b.factor.value →
                        let A := a.symbol.operator volume *
                          fourierConjugateSymbol q * b.symbol.operator volume
                        IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤ C * D * Q *
                          Real.exp (-sourcePositionWordRate ε * (max s.card u.card : ℕ)) *
                            Real.sqrt (weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ :=
    uniform_source_layer_density_sandwich_exponential ε hT N M
  have hc : 0 < sourcePositionWordRate ε := sourcePositionWordRate_pos ε
  refine ⟨Q * finiteLayerCubeBudget (sourcePositionWordRate ε) 2,
    mul_nonneg hQ (finiteLayerCubeBudget_nonneg hc 2), d₀, hd₀, ?_⟩
  intro d hd q hq hreal t ht htT C D hC hD a b ha hb haC hbD s u hs hu
  obtain ⟨K, hK⟩ := exists_uniform_finite_source_layer_cutoff ε t d
  let Z := fourierConjugateSymbol q
  let R := C * D * Q
  let B := weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2
  have hR : 0 ≤ R := by positivity
  have hd4 : 4 ≤ d := hd₀.trans hd
  have hW : 0 ≤ weyl d 1 ((d : ℝ) / 2) :=
    (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le
  have hB : 0 ≤ B := mul_nonneg hW (integral_nonneg fun x => sq_nonneg _)
  have hl (ns : Fin 2 → Fin (K + 1)) :
      IsHilbertSchmidt (sourceLayerSandwich a b Z ns) ∧
        hilbertSchmidtNorm (sourceLayerSandwich a b Z ns) ≤ R *
          Real.exp (-sourcePositionWordRate ε *
            ((layerTupleMaximum ns : ℝ) + (max s.card u.card : ℕ))) * Real.sqrt B := by
    have h := h₀ d hd q hq hreal t ht htT C D hC hD a b ha hb haC hbD
      s u hs hu (ns 0).val (ns 1).val
    dsimp only at h
    rw [← layerTupleMaximum_two] at h
    exact h
  have hsum := hilbertSchmidt_layer_cube_sum_le hc hR hB 2 K (max s.card u.card)
    (sourceLayerSandwich a b Z) hl
  rw [sourceLayerSandwich_sum a b Z K hK] at hsum
  exact ⟨hsum.1, hsum.2.trans_eq (by dsimp only [R, B, finiteLayerCubeBudget]; ring)⟩

end HighDimensionalNeumannPolya
