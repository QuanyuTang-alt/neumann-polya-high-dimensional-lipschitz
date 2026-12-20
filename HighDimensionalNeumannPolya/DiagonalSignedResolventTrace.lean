module

public import HighDimensionalNeumannPolya.DiagonalSignedWeightedCorrection
public import HighDimensionalNeumannPolya.UniformFiniteSourceTrace

/-!
The ordinary and central whole diagonal sums have actual classical
resolvent trace errors. All six source columns and both inverse
estimates are supplied by their original models.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1500000

theorem uniform_ordinaryDiagonalSigned_rawAngular_resolvent_trace (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
      ∀ d : ℕ, ∀ hdim : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l u σ Λ M M' : ℝ, ∀ hδt : δ ≤ t, ∀ htT : t ≤ T,
              ∀ hl : 0 ≤ l, ∀ hl2 : l ≤ 2, ∀ hu : 0 < u,
                ∀ hΛ : Λ₀ ≤ Λ, ∀ hM : 0 ≤ M, ∀ hM' : 0 ≤ M',
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ j : Fin d, ∀ hσ : |σ| = 1, ∀ huε : u ≤ ε * decayWeight j.val,
                      ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                        ∀ hvb : ∀ y, |b y| ≤ 1, ∀ hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                          ∀ hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j,
                              ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                PhysicalBandSupported w b →
                                  ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                    ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                      ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                        ∀ hvg : ∀ m y, |g m y| ≤ 1,
                                          ∀ hdg : ∀ m y, ‖fderiv ℝ (g m) y‖ ≤ M',
                                            (∀ y, ∑ m ∈ s, g m y * g m y = 1) →
                                              let hd2 : 2 ≤ d := by omega
                                              let z := ordinarySignedHPartSourceFactor hd2 ε ha hδ
                                                hδt htT hl hl2 hε hεδ hΛ₀ hΛ hM r hr j hσ hu huε
                                                b hb hvb hdb hang
                                              let V := fun m => (angularBoundedSymbol (g m)
                                                (hg m) (hvg m)).operator volume
                                              let W := (angularBoundedSymbol b hb hvb).operator volume *
                                                (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ
                                                  r hr j hσ hu huε).operator volume
                                              let R := relativeResolvent ((Λ⁻¹ : ℂ) •
                                                (W * finiteDiagonalConjugation s V
                                                  (originalSignedNumerator Ω ε ha (hδ.trans_le hδt)) * W))
                                              let P := positionProjection Ω
                                              IsTraceClass (R - 1 - P * z.symbol.operator volume * P) ∧
                                                operatorTrace (R - 1 - P * z.symbol.operator volume * P) =
                                                  operatorTrace (R - 1) -
                                                    (domainVolume (Ω : Set (Point d)) : ℂ) *
                                                      ∫ ξ, z.factor.value (physicalMomentum ξ) ∧
                                                ‖operatorTrace (R - 1 - P * z.symbol.operator volume * P)‖ ≤
                                                  Λ⁻¹ * C * (1 + (s.card : ℝ)) ^ 2 *
                                                    (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
                                                      Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                        relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ :=
    uniform_ordinarySigned_shared_angular_estimates ε ha hδ hT hΛ₀ hε hεδ
  let K : ℝ := (T + 3) ^ 2 / (3 / 50 * δ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨uniformSignedResolventErrorConstant Q K Λ₀,
    uniformSignedResolventErrorConstant_nonneg hQ hK hΛ₀, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l u σ Λ M M' hδt htT hl hl2 hu hΛ hM hM'
    r hr j hσ huε b hb hvb hdb hang v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
  have hd2 : 2 ≤ d := by omega
  let J := ordinaryInverseRootSourceFactor hd2 ε hδ hδt htT hl hl2 hε hεδ r hr j hσ hu huε
  let q := ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hu huε
  let z := ordinarySignedHPartSourceFactor hd2 ε ha hδ hδt htT hl hl2 hε hεδ
    hΛ₀ hΛ hM r hr j hσ hu huε b hb hvb hdb hang
  let A := fun m => controlledSignedEndpoint ε ha t (fun y => b y * g m y) (add_nonneg hM hM')
    (hb.mul (hg m)) (angularProduct_abs_le_one hvb (hvg m))
      (angularProduct_fderiv_le hb (hg m) hdb (hdg m) hvb (hvg m)) J
  let X := fun m => controlledSignedXEndpoint ε ha t (fun y => b y * g m y) (add_nonneg hM hM')
    (hb.mul (hg m)) (angularProduct_abs_le_one hvb (hvg m))
      (angularProduct_fderiv_le hb (hg m) hdb (hdg m) hvb (hvg m)) J
  let V := fun m => (angularBoundedSymbol (g m) (hg m) (hvg m)).operator volume
  let W := (angularBoundedSymbol b hb hvb).operator volume * q.operator volume
  let τ : ℝ≥0 := 1
  have hτ : 0 < τ := by norm_num [τ]
  have hnum : (∑ m ∈ s, sourceThreeWeightNumerator Ω hτ (A m) (X m) (controlledSignedH ε ha t)) =
      W * finiteDiagonalConjugation s V (originalSignedNumerator Ω ε ha (hδ.trans_le hδt)) * W :=
    angularProductNumerator_sum_operator Ω hfinite hτ ε ha (hδ.trans_le hδt) hM hM'
      b hb hvb hdb s g hg hvg hdg J q
        (ordinaryInverseRootSourceFactor_symbol hd2 ε hδ hδt htT hl hl2 hε hεδ r hr j hσ hu huε)
  have hνsum : (∑ m ∈ s, threeWeightReference ((A m).symbol.operator volume)
      ((X m).symbol.operator volume) ((controlledSignedH ε ha t).symbol.operator volume)) =
      (controlledSignedNu ε ha t b hM hb hvb hdb J).symbol.operator volume := by
    dsimp only [A, X]
    simp_rw [← controlledSignedNu_operator]
    exact angularProductNu_sum_operator ε ha hM hM' b hb hvb hdb s g hg hvg hdg hs J
  have hscalar := ordinarySignedHPartSourceFactor_relativeResolvent hd2 ε ha hδ hδt htT
    hl hl2 hε hεδ hΛ₀ hΛ hM r hr j hσ hu huε b hb hvb hdb hang
  have hfixed : IsSelfAdjoint
      (finiteDiagonalConjugation s V (originalSignedNumerator Ω ε ha (hδ.trans_le hδt))) :=
    finiteDiagonalConjugation_selfAdjoint s V _
      (fun m _ => BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _))
      (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt))
  have hbang (ξ : Point d) (hξ : (angularBoundedSymbol b hb hvb).symbol ξ ≠ 0) :
      1 / 25 ≤ σ * physicalMomentum ξ j :=
    hang _ (by simpa only [angularBoundedSymbol, ne_eq, Complex.ofReal_eq_zero] using hξ)
  have hraw := ordinaryFixedNumerator_sourceSupported_weighted_resolvent ε ha
    hδ hδt hl hl2 hε hεδ r hr j hσ hu huε (angularBoundedSymbol b hb hvb)
    (fun _ => Complex.conj_ofReal _) hbang
    (finiteDiagonalConjugation s V (originalSignedNumerator Ω ε ha (hδ.trans_le hδt)))
    hfixed (sourceMask_mul_finiteDiagonal _ _ s V
      (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha (hδ.trans_le hδt))
      (fun m _ => boundedSymbol_operator_mul_comm volume _ (angularBoundedSymbol (g m)
        (hg m) (hvg m)))) (Λ := Λ)
  have hweighted : ‖Ring.inverse (1 + (controlledSignedWeightPart ε t).symbol.operator volume) *
      relativeResolvent ((Λ⁻¹ : ℂ) • (∑ m ∈ s,
        sourceThreeWeightNumerator Ω hτ (A m) (X m) (controlledSignedH ε ha t))) *
          Ring.inverse (1 + (controlledSignedWeightPart ε t).symbol.operator volume)‖ ≤ K * u⁻¹ := by
    rw [hnum, controlledSignedWeightPart_operator]
    apply hraw.2.trans
    calc
      _ ≤ (T + 3) ^ 2 / (3 / 50 * δ * u) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)
      _ = _ := by simp only [K, div_eq_mul_inv, mul_inv_rev]; ring
  have he (m : ι) (_hm : m ∈ s) := h₀ d hdim Ω hfinite hpos t l u σ Λ M M'
    hδt htT hl hl2 hu hΛ hM hM' r hr j hσ huε b hb hvb hdb hang
      (g m) (hg m) (hvg m) (hdg m) v w hbv hbw n hnv hnw τ hτ
  have hu1 : u ≤ 1 := (huε.trans ((mul_le_mul_of_nonneg_left
    (decayWeight_le_one j.val) ε.coe_nonneg).trans_eq (mul_one _))).trans
      (hε.trans (by norm_num))
  have hh := finiteSourceShared_uniform_weighted_trace_error Ω hfinite hτ s A X
    (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) z hΛ₀ hΛ hQ hK
    (add_nonneg hM hM') hu hu1 n (relativeHeatMass_nonneg Ω hfinite hpos (by omega)) he
    (by rw [hnum]; exact hraw.1)
    (by rw [hνsum]; exact hscalar.1)
    (by rw [hνsum]; exact hscalar.2)
    (controlledSignedWeight_isUnit ε t) hweighted
  dsimp only at hh ⊢
  rw [hnum] at hh
  exact hh

theorem uniform_centralDiagonalSigned_rawAngular_resolvent_trace (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
      ∀ d : ℕ, ∀ hdim : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l u Λ M M' : ℝ, ∀ hδt : δ ≤ t, ∀ htT : t ≤ T,
              ∀ hl : 0 ≤ l, ∀ hl2 : l ≤ 2, ∀ hu : 0 < u, ∀ hu2 : u ≤ 1 / 2,
                ∀ hΛ : Λ₀ ≤ Λ, ∀ hM : 0 ≤ M, ∀ hM' : 0 ≤ M',
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                      ∀ hvb : ∀ y, |b y| ≤ 1, ∀ hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                        ∀ hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5,
                            ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                              PhysicalBandSupported w b →
                                ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                  ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                    ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                      ∀ hvg : ∀ m y, |g m y| ≤ 1,
                                        ∀ hdg : ∀ m y, ‖fderiv ℝ (g m) y‖ ≤ M',
                                          (∀ y, ∑ m ∈ s, g m y * g m y = 1) →
                                            let hd2 : 2 ≤ d := by omega
                                            let z := centralSignedHPartSourceFactor hd2 ε ha hδ
                                              hδt htT hl hl2 hu hu2 (hε.trans (by norm_num))
                                              hΛ₀ hΛ hM r hr b hb hvb hdb hang
                                            let V := fun m => (angularBoundedSymbol (g m)
                                              (hg m) (hvg m)).operator volume
                                            let W := (angularBoundedSymbol b hb hvb).operator volume *
                                              (centralUpperInverseRootSymbol ε hδ hδt hl r hr u
                                                ).operator volume
                                            let R := relativeResolvent ((Λ⁻¹ : ℂ) •
                                              (W * finiteDiagonalConjugation s V
                                                (originalSignedNumerator Ω ε ha (hδ.trans_le hδt)) * W))
                                            let P := positionProjection Ω
                                            IsTraceClass (R - 1 - P * z.symbol.operator volume * P) ∧
                                              operatorTrace (R - 1 - P * z.symbol.operator volume * P) =
                                                operatorTrace (R - 1) -
                                                  (domainVolume (Ω : Set (Point d)) : ℂ) *
                                                    ∫ ξ, z.factor.value (physicalMomentum ξ) ∧
                                              ‖operatorTrace (R - 1 - P * z.symbol.operator volume * P)‖ ≤
                                                Λ⁻¹ * C * (1 + (s.card : ℝ)) ^ 2 *
                                                  (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
                                                    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                      relativeHeatMass Ω hfinite := by
  have hε1 : (ε : ℝ) ≤ 1 := hε.trans (by norm_num)
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ :=
    uniform_centralSigned_shared_angular_estimates ε ha hδ hT hΛ₀ hε1
  let K : ℝ := (T + 3) ^ 2
  have hK : 0 ≤ K := sq_nonneg _
  refine ⟨uniformSignedResolventErrorConstant Q K Λ₀,
    uniformSignedResolventErrorConstant_nonneg hQ hK hΛ₀, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l u Λ M M' hδt htT hl hl2 hu hu2 hΛ hM hM'
    r hr b hb hvb hdb hang v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
  have hd2 : 2 ≤ d := by omega
  have huabs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu]
  let J := centralInverseRootSourceFactor hd2 ε hδ hδt htT hl hl2 hε1 r hr huabs
  let q := centralUpperInverseRootSymbol ε hδ hδt hl r hr u
  let z := centralSignedHPartSourceFactor hd2 ε ha hδ hδt htT hl hl2 hu hu2 hε1
    hΛ₀ hΛ hM r hr b hb hvb hdb hang
  let A := fun m => controlledSignedEndpoint ε ha t (fun y => b y * g m y) (add_nonneg hM hM')
    (hb.mul (hg m)) (angularProduct_abs_le_one hvb (hvg m))
      (angularProduct_fderiv_le hb (hg m) hdb (hdg m) hvb (hvg m)) J
  let X := fun m => controlledSignedXEndpoint ε ha t (fun y => b y * g m y) (add_nonneg hM hM')
    (hb.mul (hg m)) (angularProduct_abs_le_one hvb (hvg m))
      (angularProduct_fderiv_le hb (hg m) hdb (hdg m) hvb (hvg m)) J
  let V := fun m => (angularBoundedSymbol (g m) (hg m) (hvg m)).operator volume
  let W := (angularBoundedSymbol b hb hvb).operator volume * q.operator volume
  let τ : ℝ≥0 := 1
  have hτ : 0 < τ := by norm_num [τ]
  have hnum : (∑ m ∈ s, sourceThreeWeightNumerator Ω hτ (A m) (X m) (controlledSignedH ε ha t)) =
      W * finiteDiagonalConjugation s V (originalSignedNumerator Ω ε ha (hδ.trans_le hδt)) * W :=
    angularProductNumerator_sum_operator Ω hfinite hτ ε ha (hδ.trans_le hδt) hM hM'
      b hb hvb hdb s g hg hvg hdg J q
        (centralInverseRootSourceFactor_symbol hd2 ε hδ hδt htT hl hl2 hε1 r hr huabs)
  have hνsum : (∑ m ∈ s, threeWeightReference ((A m).symbol.operator volume)
      ((X m).symbol.operator volume) ((controlledSignedH ε ha t).symbol.operator volume)) =
      (controlledSignedNu ε ha t b hM hb hvb hdb J).symbol.operator volume := by
    dsimp only [A, X]
    simp_rw [← controlledSignedNu_operator]
    exact angularProductNu_sum_operator ε ha hM hM' b hb hvb hdb s g hg hvg hdg hs J
  have hscalar := centralSignedHPartSourceFactor_relativeResolvent hd2 ε ha hδ hδt htT
    hl hl2 hu hu2 hε1 hΛ₀ hΛ hM r hr b hb hvb hdb hang
  have hfixed : IsSelfAdjoint
      (finiteDiagonalConjugation s V (originalSignedNumerator Ω ε ha (hδ.trans_le hδt))) :=
    finiteDiagonalConjugation_selfAdjoint s V _
      (fun m _ => BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _))
      (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt))
  have hbang (ξ : Point d) (hξ : (angularBoundedSymbol b hb hvb).symbol ξ ≠ 0) :
      ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5 :=
    hang _ (by simpa only [angularBoundedSymbol, ne_eq, Complex.ofReal_eq_zero] using hξ)
  have hraw := centralFixedNumerator_sourceSupported_weighted_resolvent ε (by omega) ha
    hδ hδt hl hl2 hε hu hu2 r hr (angularBoundedSymbol b hb hvb)
    (fun _ => Complex.conj_ofReal _) hbang
    (finiteDiagonalConjugation s V (originalSignedNumerator Ω ε ha (hδ.trans_le hδt)))
    hfixed (sourceMask_mul_finiteDiagonal _ _ s V
      (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha (hδ.trans_le hδt))
      (fun m _ => boundedSymbol_operator_mul_comm volume _ (angularBoundedSymbol (g m)
        (hg m) (hvg m)))) (Λ := Λ)
  have hweighted : ‖Ring.inverse (1 + (controlledSignedWeightPart ε t).symbol.operator volume) *
      relativeResolvent ((Λ⁻¹ : ℂ) • (∑ m ∈ s,
        sourceThreeWeightNumerator Ω hτ (A m) (X m) (controlledSignedH ε ha t))) *
          Ring.inverse (1 + (controlledSignedWeightPart ε t).symbol.operator volume)‖ ≤ K * u⁻¹ := by
    rw [hnum, controlledSignedWeightPart_operator]
    apply hraw.2.trans
    have hsq : (t + 3) ^ 2 ≤ (T + 3) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact (div_le_div_of_nonneg_right hsq hu.le).trans_eq
      (by simp only [K, div_eq_mul_inv])
  have he (m : ι) (_hm : m ∈ s) := h₀ d hdim Ω hfinite hpos t l u Λ M M'
    hδt htT hl hl2 hu hu2 hΛ hM hM' r hr b hb hvb hdb hang
      (g m) (hg m) (hvg m) (hdg m) v w hbv hbw n hnv hnw τ hτ
  have hh := finiteSourceShared_uniform_weighted_trace_error Ω hfinite hτ s A X
    (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) z hΛ₀ hΛ hQ hK
    (add_nonneg hM hM') hu (hu2.trans (by norm_num)) n
    (relativeHeatMass_nonneg Ω hfinite hpos (by omega)) he
    (by rw [hnum]; exact hraw.1)
    (by rw [hνsum]; exact hscalar.1)
    (by rw [hνsum]; exact hscalar.2)
    (controlledSignedWeight_isUnit ε t) hweighted
  dsimp only at hh ⊢
  rw [hnum] at hh
  exact hh

theorem uniform_ordinaryDiagonalSigned_resolvent_trace (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
      ∀ d : ℕ, ∀ hdim : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l u σ Λ M M' : ℝ, ∀ hδt : δ ≤ t, ∀ htT : t ≤ T,
              ∀ hl : 0 ≤ l, ∀ hl2 : l ≤ 2, ∀ hu : 0 < u,
                ∀ hΛ : Λ₀ ≤ Λ, ∀ hM : 0 ≤ M, ∀ hM' : 0 ≤ M',
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ j : Fin d, ∀ hσ : |σ| = 1, ∀ huε : u ≤ ε * decayWeight j.val,
                      ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                        ∀ hvb : ∀ y, |b y| ≤ 1, ∀ hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                          ∀ hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j,
                            (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                              ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                PhysicalBandSupported w b →
                                  ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                    ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                      ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                        ∀ hvg : ∀ m y, |g m y| ≤ 1,
                                          ∀ hdg : ∀ m y, ‖fderiv ℝ (g m) y‖ ≤ M',
                                            (∀ y, ∑ m ∈ s, g m y * g m y = 1) →
                                              let hd2 : 2 ≤ d := by omega
                                              let z := ordinarySignedHPartSourceFactor hd2 ε ha hδ
                                                hδt htT hl hl2 hε hεδ hΛ₀ hΛ hM r hr j hσ hu huε
                                                b hb hvb hdb hang
                                              let V := fun m => (angularBoundedSymbol (g m)
                                                (hg m) (hvg m)).operator volume
                                              let W := (angularBoundedSymbol b hb hvb).operator volume *
                                                (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ
                                                  r hr j hσ hu huε).operator volume
                                              let R := relativeResolvent ((Λ⁻¹ : ℂ) •
                                                (W * finiteDiagonalConjugation s V
                                                  (originalSignedNumerator Ω ε ha (hδ.trans_le hδt)) * W))
                                              let P := positionProjection Ω
                                              IsTraceClass (R - 1 - P * z.symbol.operator volume * P) ∧
                                                operatorTrace (R - 1 - P * z.symbol.operator volume * P) =
                                                  operatorTrace (R - 1) -
                                                    (domainVolume (Ω : Set (Point d)) : ℂ) *
                                                      ∫ ξ, z.factor.value (physicalMomentum ξ) ∧
                                                ‖operatorTrace (R - 1 - P * z.symbol.operator volume * P)‖ ≤
                                                  Λ⁻¹ * C * (1 + (s.card : ℝ)) ^ 2 *
                                                    (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
                                                      Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                        relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryDiagonalSigned_rawAngular_resolvent_trace ε ha hδ hT hΛ₀ hε hεδ
  refine ⟨C, hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l u σ Λ M M' hδt htT hl hl2 hu hΛ hM hM'
    r hr j hσ huε b hb hvb hdb hang _hsource v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
  exact h₀ d hdim Ω hfinite hpos t l u σ Λ M M' hδt htT hl hl2 hu hΛ hM hM'
    r hr j hσ huε b hb hvb hdb hang v w hbv hbw n hnv hnw ι s g hg hvg hdg hs

theorem uniform_centralDiagonalSigned_resolvent_trace (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
      ∀ d : ℕ, ∀ hdim : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l u Λ M M' : ℝ, ∀ hδt : δ ≤ t, ∀ htT : t ≤ T,
              ∀ hl : 0 ≤ l, ∀ hl2 : l ≤ 2, ∀ hu : 0 < u, ∀ hu2 : u ≤ 1 / 2,
                ∀ hΛ : Λ₀ ≤ Λ, ∀ hM : 0 ≤ M, ∀ hM' : 0 ≤ M',
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                      ∀ hvb : ∀ y, |b y| ≤ 1, ∀ hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                        ∀ hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5,
                          (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                            ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                              PhysicalBandSupported w b →
                                ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                  ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                    ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                      ∀ hvg : ∀ m y, |g m y| ≤ 1,
                                        ∀ hdg : ∀ m y, ‖fderiv ℝ (g m) y‖ ≤ M',
                                          (∀ y, ∑ m ∈ s, g m y * g m y = 1) →
                                            let hd2 : 2 ≤ d := by omega
                                            let z := centralSignedHPartSourceFactor hd2 ε ha hδ
                                              hδt htT hl hl2 hu hu2 (hε.trans (by norm_num))
                                              hΛ₀ hΛ hM r hr b hb hvb hdb hang
                                            let V := fun m => (angularBoundedSymbol (g m)
                                              (hg m) (hvg m)).operator volume
                                            let W := (angularBoundedSymbol b hb hvb).operator volume *
                                              (centralUpperInverseRootSymbol ε hδ hδt hl r hr u
                                                ).operator volume
                                            let R := relativeResolvent ((Λ⁻¹ : ℂ) •
                                              (W * finiteDiagonalConjugation s V
                                                (originalSignedNumerator Ω ε ha (hδ.trans_le hδt)) * W))
                                            let P := positionProjection Ω
                                            IsTraceClass (R - 1 - P * z.symbol.operator volume * P) ∧
                                              operatorTrace (R - 1 - P * z.symbol.operator volume * P) =
                                                operatorTrace (R - 1) -
                                                  (domainVolume (Ω : Set (Point d)) : ℂ) *
                                                    ∫ ξ, z.factor.value (physicalMomentum ξ) ∧
                                              ‖operatorTrace (R - 1 - P * z.symbol.operator volume * P)‖ ≤
                                                Λ⁻¹ * C * (1 + (s.card : ℝ)) ^ 2 *
                                                  (1 + (M + M')) ^ 20 * u⁻¹ ^ 21 *
                                                    Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                      relativeHeatMass Ω hfinite := by
  obtain ⟨C, hC, d₀, hd₀, h₀⟩ :=
    uniform_centralDiagonalSigned_rawAngular_resolvent_trace ε ha hδ hT hΛ₀ hε
  refine ⟨C, hC, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l u Λ M M' hδt htT hl hl2 hu hu2 hΛ hM hM'
    r hr b hb hvb hdb hang _hsource v w hbv hbw n hnv hnw ι s g hg hvg hdg hs
  exact h₀ d hdim Ω hfinite hpos t l u Λ M M' hδt htT hl hl2 hu hu2 hΛ hM hM'
    r hr b hb hvb hdb hang v w hbv hbw n hnv hnw ι s g hg hvg hdg hs

end HighDimensionalNeumannPolya
