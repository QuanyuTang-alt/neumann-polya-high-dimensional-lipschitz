module

public import HighDimensionalNeumannPolya.AngularProductControl
public import HighDimensionalNeumannPolya.OriginalCutoffParameterProducts
public import HighDimensionalNeumannPolya.FiniteDiagonalConjugation
public import HighDimensionalNeumannPolya.SourceCutoffFiniteReconstruction

/-!
The displacement and ordinary cutoff changes are summed before the
trace logarithm is formed. All three source estimates retain the one
common scalar source. Their cardinality loss is linear.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem angularProductInverse_sum_sandwich
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hvb : ∀ y, |b y| ≤ 1)
    (s : Finset ι) (g : ι → Point d → ℝ)
    (hg : ∀ m, ContDiff ℝ 1 (g m)) (hvg : ∀ m y, |g m y| ≤ 1)
    (q : BoundedSymbol (Point d)) (Z : FreeL2 d →L[ℂ] FreeL2 d) :
    let V := fun m => (angularBoundedSymbol (g m) (hg m) (hvg m)).operator volume
    let W := (originalCutoffAngularInverseSymbol b hb hvb q).operator volume
    (∑ m ∈ s, (originalCutoffAngularInverseSymbol (fun y => b y * g m y) (hb.mul (hg m))
      (angularProduct_abs_le_one hvb (hvg m)) q).operator volume * Z *
        (originalCutoffAngularInverseSymbol (fun y => b y * g m y) (hb.mul (hg m))
          (angularProduct_abs_le_one hvb (hvg m)) q).operator volume) =
      W * finiteDiagonalConjugation s V Z * W := by
  let V := fun m => (angularBoundedSymbol (g m) (hg m) (hvg m)).operator volume
  let W := (originalCutoffAngularInverseSymbol b hb hvb q).operator volume
  have he (m : ι) :
      (originalCutoffAngularInverseSymbol (fun y => b y * g m y) (hb.mul (hg m))
        (angularProduct_abs_le_one hvb (hvg m)) q).operator volume = W * V m := by
    rw [originalCutoffAngularInverseSymbol, boundedSymbolMul_operator,
      angularBoundedSymbol_product_operator hb (hg m) hvb (hvg m)]
    dsimp only [W, V]
    rw [originalCutoffAngularInverseSymbol, boundedSymbolMul_operator, mul_assoc,
      boundedSymbol_operator_mul_comm volume (angularBoundedSymbol (g m) (hg m) (hvg m)),
      ← mul_assoc]
  have hw (m : ι) (_hm : m ∈ s) : Commute (V m) W :=
    boundedSymbol_operator_mul_comm volume _ _
  dsimp only
  rw [finiteDiagonalConjugation_sandwich s V W Z hw]
  apply Finset.sum_congr rfl
  intro m hm
  rw [he, ← (hw m hm).eq]
  simp only [mul_assoc]
  rw [(hw m hm).eq]

theorem cutoffProducts_finset_sum
    (s : Finset ι) (U Y : ι → FreeL2 d →L[ℂ] FreeL2 d)
    (F P v : FreeL2 d →L[ℂ] FreeL2 d) (BU BY BL : ℝ)
    (hh : ∀ m ∈ s, IsTraceClass (U m) ∧ operatorTrace (U m) = 0 ∧
      IsHilbertSchmidt (F * U m * F) ∧ hilbertSchmidtNorm (F * U m * F) ≤ BU ∧
      IsTraceClass (F * Y m * F) ∧ traceNorm (F * Y m * F) ≤ BY ∧
      IsTraceClass (P * v * U m) ∧ ‖operatorTrace (P * v * U m)‖ ≤ BL) :
    IsTraceClass (∑ m ∈ s, U m) ∧ operatorTrace (∑ m ∈ s, U m) = 0 ∧
      IsHilbertSchmidt (F * (∑ m ∈ s, U m) * F) ∧
        hilbertSchmidtNorm (F * (∑ m ∈ s, U m) * F) ≤ s.card * BU ∧
      IsTraceClass (F * (∑ m ∈ s, Y m) * F) ∧
        traceNorm (F * (∑ m ∈ s, Y m) * F) ≤ s.card * BY ∧
      IsTraceClass (P * v * (∑ m ∈ s, U m)) ∧
        ‖operatorTrace (P * v * (∑ m ∈ s, U m))‖ ≤ s.card * BL := by
  have hU := operatorTrace_finset_sum s U (fun m hm => (hh m hm).1)
  have hA := finiteHilbertSchmidt_sum s (fun m => F * U m * F)
    (fun m hm => (hh m hm).2.2.1)
  have hY := traceNorm_finset_sum_le s (fun m => F * Y m * F)
    (fun m hm => (hh m hm).2.2.2.2.1)
  have hlin := finiteTrace_sum_bound s (fun m => P * v * U m) (fun _ => BL)
    (fun m hm => (hh m hm).2.2.2.2.2.2.1)
    (fun m hm => (hh m hm).2.2.2.2.2.2.2)
  have heA : (∑ m ∈ s, F * U m * F) = F * (∑ m ∈ s, U m) * F := by
    simp only [Finset.mul_sum, Finset.sum_mul]
  have heY : (∑ m ∈ s, F * Y m * F) = F * (∑ m ∈ s, Y m) * F := by
    simp only [Finset.mul_sum, Finset.sum_mul]
  have heL : (∑ m ∈ s, P * v * U m) = P * v * (∑ m ∈ s, U m) := by
    simp only [Finset.mul_sum]
  rw [heA] at hA
  rw [heY] at hY
  rw [heL] at hlin
  refine ⟨hU.1, ?_, hA.1, hA.2.trans ?_, hY.1, hY.2.trans ?_, hlin.1, ?_⟩
  · rw [hU.2]
    exact Finset.sum_eq_zero fun m hm => (hh m hm).2.1
  · simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (fun m hm => (hh m hm).2.2.2.1)
  · simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (fun m hm => (hh m hm).2.2.2.2.2.1)
  · simpa only [Finset.sum_const, nsmul_eq_mul] using hlin.2

set_option maxHeartbeats 1000000 in
theorem uniform_diagonal_cutoff_parameter_products (ε : ℝ≥0) {a T : ℝ}
    (ha : 0 < a) (hT : 0 ≤ T) (N P : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f : Point d → ℝ,
          ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
            ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T → ∀ M M' C D u : ℝ,
              ∀ _hM : 0 ≤ M, ∀ _hM' : 0 ≤ M', 0 ≤ C → 0 ≤ D → 0 < u →
                ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b, ∀ hvb : ∀ y, |b y| ≤ 1,
                  ∀ _hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                    ∀ J : ComplexSourceFactor ε t d, J.degree ≤ N → J.bound ≤ C →
                      ∀ q : BoundedSymbol (Point d),
                        (∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) →
                          ∀ z : SupportedComplexSourceFactor ε t d,
                            z.factor.degree ≤ P →
                              z.factor.bound ≤ D * (1 + (M + M')) ^ 2 * u⁻¹ ^ 2 →
                                ∀ v : Finset (Fin d), PhysicalBandSupported v b →
                                  ∀ n : ℕ, n ≤ v.card →
                                    ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                      ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                        ∀ hvg : ∀ m y, |g m y| ≤ 1,
                                          ∀ _hdg : ∀ m y, ‖fderiv ℝ (g m) y‖ ≤ M',
                                            let V := fun m => (angularBoundedSymbol (g m)
                                              (hg m) (hvg m)).operator volume
                                            let W := (originalCutoffAngularInverseSymbol b hb hvb q
                                              ).operator volume
                                            let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t
                                              ).operator volume
                                            let U := W * finiteDiagonalConjugation s V
                                              (originalCutoffDisplacementChange hf ε ha ht) * W
                                            let Y := W * finiteDiagonalConjugation s V
                                              (originalCutoffOrdinaryChange hf hL ε ha ht) * W
                                            let e := Real.exp (-sourceColumnWordRate ε * (n : ℝ))
                                            IsTraceClass U ∧ operatorTrace U = 0 ∧
                                              IsHilbertSchmidt (F * U * F) ∧
                                              hilbertSchmidtNorm (F * U * F) ≤
                                                Real.sqrt L * C ^ 2 * (s.card * Q) *
                                                  (1 + (M + M')) ^ 2 * e *
                                                    Real.sqrt (relativeHeatMass Ω hfinite) ∧
                                              IsTraceClass (F * Y * F) ∧ traceNorm (F * Y * F) ≤
                                                cutoffOrdinaryCoefficient L *
                                                  (1 + weightedCutoffSourceBudget ε ha 0 C) ^ 4 *
                                                    (s.card * Q) * (1 + (M + M')) ^ 4 * e *
                                                      relativeHeatMass Ω hfinite ∧
                                              IsTraceClass (positionProjection Ω * z.symbol.operator volume * U) ∧
                                              ‖operatorTrace (positionProjection Ω * z.symbol.operator volume * U)‖ ≤
                                                Real.sqrt L * C ^ 2 * D * (s.card * Q) *
                                                  (1 + (M + M')) ^ 4 * u⁻¹ ^ 2 * e *
                                                    relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_original_cutoff_parameter_products ε ha hT N P
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f hf t ht htT M M' C D u hM hM' hC hD hu
    b hb hvb hdb J hN hJC q hq z hP hzD v hbv n hnv ι s g hg hvg hdg
  let W := fun m => (originalCutoffAngularInverseSymbol (fun y => b y * g m y)
    (hb.mul (hg m)) (angularProduct_abs_le_one hvb (hvg m)) q).operator volume
  let U := fun m => W m * originalCutoffDisplacementChange hf ε ha ht * W m
  let Y := fun m => W m * originalCutoffOrdinaryChange hf hL ε ha ht * W m
  have hprod (m : ι) (_hm : m ∈ s) :=
    h₀ d hd Ω hfinite hpos L hL f hf t ht htT (M + M') C D u (add_nonneg hM hM')
      hC hD hu (fun y => b y * g m y) (hb.mul (hg m))
      (angularProduct_abs_le_one hvb (hvg m))
      (angularProduct_fderiv_le hb (hg m) hdb (hdg m) hvb (hvg m)) J hN hJC q hq z hP hzD
      v (hbv.mul_right (g m)) n hnv
  have hh := cutoffProducts_finset_sum s U Y
    ((originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume)
    (positionProjection Ω) (z.symbol.operator volume) _ _ _ hprod
  have hU := angularProductInverse_sum_sandwich b hb hvb s g hg hvg q
    (originalCutoffDisplacementChange hf ε ha ht)
  have hY := angularProductInverse_sum_sandwich b hb hvb s g hg hvg q
    (originalCutoffOrdinaryChange hf hL ε ha ht)
  dsimp only [U, Y, W] at hh
  dsimp only at hU hY ⊢
  rw [hU, hY] at hh
  exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1.trans_eq (by ring),
    hh.2.2.2.2.1, hh.2.2.2.2.2.1.trans_eq (by ring),
      hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.trans_eq (by ring)⟩

end HighDimensionalNeumannPolya
