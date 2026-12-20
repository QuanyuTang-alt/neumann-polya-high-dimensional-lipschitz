module

public import HighDimensionalNeumannPolya.RetainedGMarkedProfiles
public import HighDimensionalNeumannPolya.MixedProjectionTrace

/-!
One and two damped position factors in actual retained words.
Every coefficient keeps arbitrary radial and angular cutoff powers.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def RetainedGMarkedDampedWordBound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (T G H : ℝ)
    (z : RetainedGPowers) (us : List PositiveRetainedGPowers) (v w : RetainedGPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) : Prop :=
  let P := positionProjection Ω
  let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
  let M := (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume
  let S := retainedGDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr R G v w τ hτ
  let final := us.foldl RetainedGPowers.advance z
  IsTraceClass ((P * M * projectionWord P (us.map letter)) * S) ∧
    ‖operatorTrace ((P * M * projectionWord P (us.map letter)) * S)‖ ≤
      fixedProductMarkGain ε .highG H *
        (Real.sqrt (retainedGDampedSquareConstant ε a ha δ T v w) *
          (retainedGPrefixHilbertSchmidtBudget ε a ha δ T R z us +
            retainedGMarkedCommutatorConstant ε a ha δ T final) +
          retainedGMarkedDampedTraceConstant ε a ha δ T (final.combine v) w) *
            relativeHeatMass Ω hfinite

theorem retainedGMarkedDampedWord_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) {H : ℝ} (hH : 0 ≤ H) (z : RetainedGPowers)
    (us : List PositiveRetainedGPowers) (v w : RetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    RetainedGMarkedDampedWordBound Ω hfinite ε ha hδ hδt hl hR r hr T G H z us v w τ hτ := by
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  let P := positionProjection Ω
  let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
  let M (s : RetainedGPowers) :=
    (retainedGMarkedSymbol ε ha ht hl r hr R G H s).operator volume
  let C := retainedGMarkedCommutatorConstant ε a ha δ T
  let S := retainedGDampedOperator Ω ε ha ht hl r hr R G v w τ hτ
  let final := us.foldl RetainedGPowers.advance z
  have hmerge (s : RetainedGPowers) (u : PositiveRetainedGPowers) (_hu : u ∈ us) :
      M (s.advance u) = M s * (letter u).operator :=
    retainedGMarkedSymbol_operator_mul ε ha hδ hδt hl hR r hr G H s u.powers u.positiveCutoff
  have hmarked (s : RetainedGPowers) : IsHilbertSchmidt (M s * P - P * M s) ∧
      hilbertSchmidtNorm (M s * P - P * M s) ≤
        fixedProductMarkGain ε .highG H * C s * Real.sqrt (relativeHeatMass Ω hfinite) :=
    retainedGMarkedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hp0
      r hr R G hH s
  have hc (u : PositiveRetainedGPowers) (_hu : u ∈ us) :
      ProjectionLetterControlled P (relativeHeatMass Ω hfinite) (letter u) :=
    retainedGProjectionLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR hp0 r hr G u
  have hS := retainedGDamped_hilbertSchmidt_bound Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hp r hr R G v w τ hτ
  have hefree : M z * projectionFreeProduct (us.map letter) = M final :=
    projectionPrefix_freeProduct M RetainedGPowers.advance letter us hmerge z
  have heS : P * (M z * projectionFreeProduct (us.map letter)) * S =
      P * retainedGMarkedDampedOperator Ω ε ha ht hl r hr R G H (final.combine v) w τ hτ := by
    rw [hefree, mul_assoc]
    exact congrArg (P * ·)
      (retainedGMarkedSymbol_left_damped Ω ε ha ht hl r hr R G H final v w τ hτ)
  have hsingle := retainedGMarkedDamped_bounds Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hp r hr R G hH (final.combine v) w τ hτ
  have hnSingle : ‖operatorTrace (P * (M z * projectionFreeProduct (us.map letter)) * S)‖ ≤
      fixedProductMarkGain ε .highG H *
        retainedGMarkedDampedTraceConstant ε a ha δ T (final.combine v) w *
          relativeHeatMass Ω hfinite := by
    rw [heS]
    simpa only [PositionKernelKind.amplitude, mul_one] using hsingle.2.2
  have hresult := onePositionFactor_prefix_trace_le P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (fixedProductMarkGain_pos ε .highG H).le M RetainedGPowers.advance C
    (fun _ => Real.sqrt_nonneg _) letter us hmerge hmarked hc z S hS.1 hS.2
    (heS ▸ hsingle.2.1) hnSingle
  have hbudget := (retainedGPrefix_budgets ε ha hδ hδt hl hR r hr T G z us).2.2
  dsimp only [RetainedGMarkedDampedWordBound]
  simpa only [letter, C, hbudget, P, M, S, final] using hresult

theorem uniform_retainedGMarkedDampedWords (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ R : ℝ, ∀ hR : 0 ≤ R, ∀ r : Point d,
            ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ∀ G H : ℝ, 0 ≤ H → ∀ z : RetainedGPowers,
                ∀ us : List PositiveRetainedGPowers, ∀ v w : RetainedGPowers,
                  ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                    RetainedGMarkedDampedWordBound Ω hfinite ε ha hδ hδt hl hR r hr
                      T G H z us v w τ hτ := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR r hr G H hH z us v w τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  exact retainedGMarkedDampedWord_bound Ω hfinite hpos hd4 ε ha hδ hδt htT hl hl2 hR
    hp r hr G hH z us v w τ hτ

theorem retainedGMarkedTwoDamped_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) {H : ℝ} (hH : 0 ≤ H) (z w v u : RetainedGPowers)
    (us vs : List PositiveRetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
    let S := retainedGMarkedDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr R G H z w τ hτ
    let T' := retainedGDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr R G v u τ hτ
    let Y := projectionWord P (us.map letter)
    let Z := projectionWord P (vs.map letter)
    IsTraceClass (S * Y * T' * Z) ∧
      ‖operatorTrace (S * Y * T' * Z)‖ ≤
        Real.sqrt (fixedProductMarkGain ε .highG H) *
          (retainedGProductBudget δ R us * retainedGProductBudget δ R vs *
            Real.sqrt (retainedGMarkedDampedSquareConstant ε a ha δ T z w) *
              Real.sqrt (retainedGDampedSquareConstant ε a ha δ T v u)) *
                relativeHeatMass Ω hfinite := by
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  let P := positionProjection Ω
  let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
  have hc (ys : List PositiveRetainedGPowers) :
      ∀ y ∈ ys.map letter, ProjectionLetterControlled P (relativeHeatMass Ω hfinite) y := by
    intro y hy
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
    exact retainedGProjectionLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hR hp0 r hr G q
  have hY := projectionWord_norm_le P (norm_positionProjection_le Ω) (us.map letter) (hc us)
  have hZ := projectionWord_norm_le P (norm_positionProjection_le Ω) (vs.map letter) (hc vs)
  have hYb := (retainedGPrefix_budgets ε ha hδ hδt hl hR r hr T G z us).1
  have hZb := (retainedGPrefix_budgets ε ha hδ hδt hl hR r hr T G z vs).1
  dsimp only [letter] at hY hZ
  rw [hYb] at hY
  rw [hZb] at hZ
  have hS := retainedGMarkedDamped_hilbertSchmidt_bound Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hp r hr R G hH z w τ hτ
  have hT := retainedGDamped_hilbertSchmidt_bound Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hp r hr R G v u τ hτ
  have hpair := twoPositionFactors_relativeTrace_le hS.1 hT.1
    (projectionWord P (us.map letter)) (projectionWord P (vs.map letter))
    (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) hS.2 hT.2
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  have hprod := mul_le_mul hY hZ (norm_nonneg _) (hY.trans' (norm_nonneg _))
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  calc
    _ = (‖projectionWord P (us.map letter)‖ * ‖projectionWord P (vs.map letter)‖) *
        ((Real.sqrt (fixedProductMarkGain ε .highG H) *
          Real.sqrt (retainedGMarkedDampedSquareConstant ε a ha δ T z w)) *
            Real.sqrt (retainedGDampedSquareConstant ε a ha δ T v u) *
              relativeHeatMass Ω hfinite) := by ring
    _ ≤ (retainedGProductBudget δ R us * retainedGProductBudget δ R vs) *
        ((Real.sqrt (fixedProductMarkGain ε .highG H) *
          Real.sqrt (retainedGMarkedDampedSquareConstant ε a ha δ T z w)) *
            Real.sqrt (retainedGDampedSquareConstant ε a ha δ T v u) *
              relativeHeatMass Ω hfinite) :=
      mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = _ := by ring

end HighDimensionalNeumannPolya
