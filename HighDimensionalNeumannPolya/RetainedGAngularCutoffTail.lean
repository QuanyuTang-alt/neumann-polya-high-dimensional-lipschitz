module

public import HighDimensionalNeumannPolya.RetainedGMarkedMixedWords

/-!
The angular cutoff error is the literal high-g mark at twice the cutoff
threshold. Its gain tends to zero before any dimension or domain is
chosen. This applies even to coefficients of denominator degree zero.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem exists_highGMarkGain_accuracy (ε : ℝ≥0) (C : ℝ) (hC : 0 ≤ C)
    {η : ℝ} (hη : 0 < η) :
    ∃ H₀ : ℝ, 0 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      fixedProductMarkGain ε .highG H * C ≤ η ∧
        Real.sqrt (fixedProductMarkGain ε .highG H) * C ≤ η := by
  let b := fullWeightExponent ε / 32
  have hb : 0 < b := div_pos (fullWeightExponent_pos ε) (by norm_num)
  have hs : Filter.Tendsto (fun H : ℝ => b * H) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos hb).mpr Filter.tendsto_id
  have ht : Filter.Tendsto (fun H : ℝ => Real.exp (-(b * H)) * C) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hs).mul_const C
  obtain ⟨H₁, hH₁⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hη))
  refine ⟨max H₁ 1, (by have := le_max_right H₁ (1 : ℝ); linarith only [this]), ?_⟩
  intro H hH
  have hH1 : 1 ≤ H := (le_max_right H₁ 1).trans hH
  have hH2 : H ≤ H ^ 2 := by nlinarith only [hH1]
  have hexp : Real.exp (-(b * H)) * C ≤ η := (hH₁ H ((le_max_left H₁ 1).trans hH)).le
  have hroot : Real.sqrt (fixedProductMarkGain ε .highG H) =
      Real.exp (-fullWeightExponent ε * H ^ 2 / 32) := by
    unfold fixedProductMarkGain
    have he : Real.exp (-fullWeightExponent ε * H ^ 2 / 16) =
        Real.exp (-fullWeightExponent ε * H ^ 2 / 32) ^ 2 := by
      rw [show Real.exp (-fullWeightExponent ε * H ^ 2 / 32) ^ 2 =
        Real.exp (-fullWeightExponent ε * H ^ 2 / 32) *
          Real.exp (-fullWeightExponent ε * H ^ 2 / 32) from pow_two _, ← Real.exp_add]
      congr 1
      ring
    rw [he, Real.sqrt_sq (Real.exp_pos _).le]
  have hrootle : Real.sqrt (fixedProductMarkGain ε .highG H) ≤ Real.exp (-(b * H)) := by
    rw [hroot]
    apply Real.exp_le_exp.mpr
    dsimp only [b]
    have := mul_le_mul_of_nonneg_left hH2 (fullWeightExponent_pos ε).le
    linarith only [this]
  have hgainle : fixedProductMarkGain ε .highG H ≤ Real.exp (-(b * H)) := by
    unfold fixedProductMarkGain
    apply Real.exp_le_exp.mpr
    dsimp only [b]
    have hnon := mul_nonneg (fullWeightExponent_pos ε).le (sq_nonneg H)
    have := mul_le_mul_of_nonneg_left hH2 (fullWeightExponent_pos ε).le
    linarith only [this, hnon]
  exact ⟨(mul_le_mul_of_nonneg_right hgainle hC).trans hexp,
    (mul_le_mul_of_nonneg_right hrootle hC).trans hexp⟩

variable {d : ℕ}

theorem retainedGPowerSymbol_angular_removed (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (z : FixedProductRetainedPowers) (hq : 0 < z.q) (ξ : Point d) :
    (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨z, 0⟩ hq).symbol ξ -
      (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨z, 1⟩ hq).symbol ξ =
        (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G (2 * G) ⟨z, 0⟩).symbol ξ := by
  change (physicalRetainedGPower ε a t l r R G ⟨z, 0⟩ (physicalMomentum ξ) : ℂ) -
      (physicalRetainedGPower ε a t l r R G ⟨z, 1⟩ (physicalMomentum ξ) : ℂ) =
        (physicalHighGCutoff ε (2 * G) (physicalRetainedGPower ε a t l r R G ⟨z, 0⟩)
          (physicalMomentum ξ) : ℂ)
  rw [physicalRetainedGPower_zero, physicalRetainedGPower_one, ← Complex.ofReal_sub]
  exact congrArg Complex.ofReal
    (congrFun (physicalRetainedGProduct_removed ε a t l r R G z) (physicalMomentum ξ))

theorem retainedGPowerSymbol_angular_operator_removed (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (z : FixedProductRetainedPowers) (hq : 0 < z.q) :
    (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨z, 0⟩ hq).operator volume -
      (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨z, 1⟩ hq).operator volume =
        (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G (2 * G) ⟨z, 0⟩).operator
          volume := by
  rw [← boundedSymbolSub_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  exact retainedGPowerSymbol_angular_removed ε ha hδ hδt hl hR r hr G z hq

theorem exists_retainedGMarkedProjection_tail_accuracy (ε : ℝ≥0) {a δ T R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R)
    (z : RetainedGPowers) (us : List PositiveRetainedGPowers) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              let P := positionProjection Ω
              let m := retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G (2 * G) z
              let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
              let Y := P * m.operator volume * projectionWord P (us.map letter)
              IsTraceClass Y ∧
                ‖operatorTrace Y - (domainVolume (Ω : Set (Point d)) : ℂ) *
                  ∫ ξ, m.symbol ξ * (us.map (fun u =>
                    (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G u.powers u.positiveCutoff).symbol
                      ξ)).prod‖ ≤ η * relativeHeatMass Ω hfinite := by
  let C := max (retainedGPrefixTraceBudget ε a ha δ T R z us) 0
  obtain ⟨H₀, hH₀, hacc⟩ := exists_highGMarkGain_accuracy ε C (le_max_right _ _) hη
  obtain ⟨D, hD⟩ := uniform_retainedGMarkedProjectionWords ε ha hδ
  refine ⟨H₀, hH₀, max D 4, ?_⟩
  intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hGn : 0 ≤ G := hH₀.trans hG
  have h2G : H₀ ≤ 2 * G := by linarith only [hG, hGn]
  have hword := hD d ((le_max_left D 4).trans hd) Ω hfinite hpos t hδt htT l hl hl2
    R hR r hr G (2 * G) (by positivity) z us
  have hB := relativeHeatMass_nonneg Ω hfinite hpos ((le_max_right D 4).trans hd)
  refine ⟨hword.1, hword.2.1.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ hB
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (fixedProductMarkGain_pos ε .highG _).le).trans
    (hacc (2 * G) h2G).1

theorem exists_retainedGMarkedDamped_tail_accuracy (ε : ℝ≥0) {a δ T R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R) (z : RetainedGPowers)
    (us : List PositiveRetainedGPowers) (v w : RetainedGPowers) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                let P := positionProjection Ω
                let m := retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G (2 * G) z
                let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
                let S := retainedGDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr R G v w τ hτ
                IsTraceClass ((P * m.operator volume * projectionWord P (us.map letter)) * S) ∧
                  ‖operatorTrace ((P * m.operator volume * projectionWord P (us.map letter)) * S)‖ ≤
                    η * relativeHeatMass Ω hfinite := by
  let final := us.foldl RetainedGPowers.advance z
  let C := max (Real.sqrt (retainedGDampedSquareConstant ε a ha δ T v w) *
    (retainedGPrefixHilbertSchmidtBudget ε a ha δ T R z us +
      retainedGMarkedCommutatorConstant ε a ha δ T final) +
        retainedGMarkedDampedTraceConstant ε a ha δ T (final.combine v) w) 0
  obtain ⟨H₀, hH₀, hacc⟩ := exists_highGMarkGain_accuracy ε C (le_max_right _ _) hη
  obtain ⟨D, hD⟩ := uniform_retainedGMarkedDampedWords ε ha hδ
  refine ⟨H₀, hH₀, max D 4, ?_⟩
  intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ
  have hGn : 0 ≤ G := hH₀.trans hG
  have h2G : H₀ ≤ 2 * G := by linarith only [hG, hGn]
  have hword := hD d ((le_max_left D 4).trans hd) Ω hfinite hpos t hδt htT l hl hl2
    R hR r hr G (2 * G) (by positivity) z us v w τ hτ
  have hB := relativeHeatMass_nonneg Ω hfinite hpos ((le_max_right D 4).trans hd)
  refine ⟨hword.1, hword.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ hB
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (fixedProductMarkGain_pos ε .highG _).le).trans
    (hacc (2 * G) h2G).1

theorem exists_retainedGMarkedTwoDamped_tail_accuracy (ε : ℝ≥0) {a δ T R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R) (z w v u : RetainedGPowers)
    (us vs : List PositiveRetainedGPowers) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                let P := positionProjection Ω
                let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
                let S := retainedGMarkedDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr
                  R G (2 * G) z w τ hτ
                let T' := retainedGDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr R G v u τ hτ
                let Y := projectionWord P (us.map letter)
                let Z := projectionWord P (vs.map letter)
                IsTraceClass (S * Y * T' * Z) ∧
                  ‖operatorTrace (S * Y * T' * Z)‖ ≤ η * relativeHeatMass Ω hfinite := by
  let C := max (retainedGProductBudget δ R us * retainedGProductBudget δ R vs *
    Real.sqrt (retainedGMarkedDampedSquareConstant ε a ha δ T z w) *
      Real.sqrt (retainedGDampedSquareConstant ε a ha δ T v u)) 0
  obtain ⟨H₀, hH₀, hacc⟩ := exists_highGMarkGain_accuracy ε C (le_max_right _ _) hη
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨H₀, hH₀, max D 4, ?_⟩
  intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ
  have hGn : 0 ≤ G := hH₀.trans hG
  have h2G : H₀ ≤ 2 * G := by linarith only [hG, hGn]
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  have hword := retainedGMarkedTwoDamped_trace_le Ω hfinite hpos hd4 ε ha hδ hδt htT hl hl2 hR
    hp r hr G (by positivity : 0 ≤ 2 * G) z w v u us vs τ hτ
  refine ⟨hword.1, hword.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (relativeHeatMass_nonneg Ω hfinite hpos hd4)
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)).trans
    (hacc (2 * G) h2G).2

end HighDimensionalNeumannPolya
