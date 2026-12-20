module

public import HighDimensionalNeumannPolya.RetainedGManyDampedWords
public import HighDimensionalNeumannPolya.RetainedGSingleMarkedDampedWord
public import HighDimensionalNeumannPolya.RetainedGAngularCutoffTail

/-!
Accuracy thresholds for literal words with arbitrarily many damped
vertices. Damping is fixed before choosing the threshold. The cutoff
and dimension are chosen before every domain and admissible parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem exists_highGTwoTerm_accuracy (ε : ℝ≥0) (C D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ H₀ : ℝ, 0 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      fixedProductMarkGain ε .highG H * C +
        Real.sqrt (fixedProductMarkGain ε .highG H) * D ≤ η := by
  let K := max (max C D) 0
  obtain ⟨H₀, hH₀, hacc⟩ := exists_highGMarkGain_accuracy ε K (le_max_right _ _)
    (half_pos hη)
  refine ⟨H₀, hH₀, ?_⟩
  intro H hH
  have hCK : C ≤ K := (le_max_left C D).trans (le_max_left _ _)
  have hDK : D ≤ K := (le_max_right C D).trans (le_max_left _ _)
  have h₁ := (mul_le_mul_of_nonneg_left hCK (fixedProductMarkGain_pos ε .highG H).le).trans
    (hacc H hH).1
  have h₂ := (mul_le_mul_of_nonneg_left hDK (Real.sqrt_nonneg _)).trans (hacc H hH).2
  linarith only [h₁, h₂]

theorem exists_retainedGAnchored_dimension (ε : ℝ≥0) (δ T : ℝ) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 4 ≤ d ∧ ∀ t : ℝ, δ ≤ t → t ≤ T →
      2 * (|t + 1 + 800 * (ε : ℝ) ^ 2| + 40 * ε +
        1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 1 + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨max D 4, ?_⟩
  intro d hd
  refine ⟨(le_max_right D 4).trans hd, ?_⟩
  intro t hδt htT
  have ht : 0 < t := hδ.trans_le hδt
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  rw [abs_of_nonneg (by positivity : 0 ≤ t + 1 + 800 * (ε : ℝ) ^ 2)]
  linarith only [hD, hDd, htT]

theorem exists_retainedGMarkedDamped_manyWords_tail_accuracy (ε : ℝ≥0)
    {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R)
    (z : RetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ)
    (before after : List RetainedGKernelLetter) (v : PositiveRetainedGPowers)
    {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              let S := retainedGMarkedAnchoredDampedOperator Ω ε ha (hδ.trans_le hδt) hl
                r hr R G (2 * G) z τ hτ
              let Y := retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ
                (before ++ (v, .damped) :: after)
              IsTraceClass (S * Y) ∧ ‖operatorTrace (S * Y)‖ ≤ η * relativeHeatMass Ω hfinite := by
  let C := Real.sqrt (retainedGMarkedAnchoredSquareConstant ε a ha δ T z) *
    retainedGCompactDampedHSConstant ε a ha δ T R τ before after v
  obtain ⟨H₀, hH₀, hacc⟩ := exists_highGTwoTerm_accuracy ε 0 C hη
  obtain ⟨D, hD⟩ := exists_retainedGAnchored_dimension ε δ T hδ
  refine ⟨H₀, hH₀, D, ?_⟩
  intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hGn : 0 ≤ G := hH₀.trans hG
  have h2G : H₀ ≤ 2 * G := by linarith only [hG, hGn]
  have hw := retainedGMarkedDamped_manyWords_bound Ω hfinite hpos (hD d hd).1 ε
    ha hδ hδt htT hl hl2 hR ((hD d hd).2 t hδt htT) r hr G (by positivity : 0 ≤ 2 * G)
      z τ hτ before after v
  refine ⟨hw.1, hw.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (relativeHeatMass_nonneg Ω hfinite hpos (hD d hd).1)
  simpa only [mul_zero, zero_add, C] using hacc (2 * G) h2G

theorem exists_retainedGMarkedPosition_manyDamped_tail_accuracy (ε : ℝ≥0)
    {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R)
    (z : RetainedGPowers) (us : List PositiveRetainedGPowers) (v : PositiveRetainedGPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) (before after : List RetainedGKernelLetter)
    (w : PositiveRetainedGPowers) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              let P := positionProjection Ω
              let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
              let M := (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr
                R G (2 * G) z).operator volume
              let S := retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G v τ hτ
              let Y := retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ
                (before ++ (w, .damped) :: after)
              IsTraceClass ((M * projectionWord P (us.map letter)) * S * Y) ∧
                ‖operatorTrace ((M * projectionWord P (us.map letter)) * S * Y)‖ ≤
                  η * relativeHeatMass Ω hfinite := by
  let final := (us.foldl RetainedGPowers.advance z).advance v
  let s := retainedGCompactDampedHSConstant ε a ha δ T R τ before after w
  let C := (retainedGMarkedOpenBudget ε a ha δ T R z us v +
    retainedGMarkedCommutatorConstant ε a ha δ T final) * (2 / τ) * s
  let K := Real.sqrt (retainedGMarkedAnchoredSquareConstant ε a ha δ T final) * s
  obtain ⟨H₀, hH₀, hacc⟩ := exists_highGTwoTerm_accuracy ε C K hη
  obtain ⟨D, hD⟩ := exists_retainedGAnchored_dimension ε δ T hδ
  refine ⟨H₀, hH₀, D, ?_⟩
  intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hGn : 0 ≤ G := hH₀.trans hG
  have h2G : H₀ ≤ 2 * G := by linarith only [hG, hGn]
  have hw := retainedGMarkedPosition_manyDampedWords_bound Ω hfinite hpos (hD d hd).1 ε
    ha hδ hδt htT hl hl2 hR ((hD d hd).2 t hδt htT) r hr G (by positivity : 0 ≤ 2 * G)
      z us v τ hτ before after w
  refine ⟨hw.1, hw.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (relativeHeatMass_nonneg Ω hfinite hpos (hD d hd).1)
  exact hacc (2 * G) h2G

theorem exists_retainedGMarkedAnchoredWord_tail_accuracy (ε : ℝ≥0)
    {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R)
    (z : RetainedGPowers) (us : List PositiveRetainedGPowers) (v : PositiveRetainedGPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              let P := positionProjection Ω
              let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
              let M := (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr
                R G (2 * G) z).operator volume
              let S := retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G v τ hτ
              IsTraceClass ((M * projectionWord P (us.map letter)) * S) ∧
                ‖operatorTrace ((M * projectionWord P (us.map letter)) * S)‖ ≤
                  η * relativeHeatMass Ω hfinite := by
  let C := retainedGMarkedAnchoredWordConstant ε a ha δ T R z us v
  obtain ⟨H₀, hH₀, hacc⟩ := exists_highGTwoTerm_accuracy ε C 0 hη
  obtain ⟨D, hD⟩ := exists_retainedGAnchored_dimension ε δ T hδ
  refine ⟨H₀, hH₀, D, ?_⟩
  intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hGn : 0 ≤ G := hH₀.trans hG
  have h2G : H₀ ≤ 2 * G := by linarith only [hG, hGn]
  have hw := retainedGMarkedAnchoredWord_bound Ω hfinite hpos (hD d hd).1 ε
    ha hδ hδt htT hl hl2 hR ((hD d hd).2 t hδt htT) r hr G (by positivity : 0 ≤ 2 * G)
      z us v τ hτ
  refine ⟨hw.1, hw.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (relativeHeatMass_nonneg Ω hfinite hpos (hD d hd).1)
  simpa only [mul_zero, add_zero, C] using hacc (2 * G) h2G

def retainedGCommutatorBudget (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T R : ℝ) :
    List PositiveRetainedGPowers → ℝ
  | [] => 0
  | u :: us => fixedProductLowXBound δ R u.powers.retained.powers *
      retainedGCommutatorBudget ε a ha δ T R us +
        retainedGCommutatorConstant ε a ha δ T u.powers * retainedGProductBudget δ R us

theorem retainedGProjectionWord_commutatorBudget {d : ℕ} (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (T G : ℝ) (us : List PositiveRetainedGPowers) :
    projectionCommutatorBudget
      (us.map (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G)) =
        retainedGCommutatorBudget ε a ha δ T R us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, projectionCommutatorBudget, retainedGCommutatorBudget,
      retainedGProjectionLetter_bound, retainedGProjectionLetter_commutatorBound, ih,
      (retainedGPrefix_budgets ε ha hδ hδt hl hR r hr T G u.powers us).1]

theorem exists_retainedGMarkedSingleDampedWord_tail_accuracy (ε : ℝ≥0)
    {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R)
    (z v : RetainedGPowers) (us : List PositiveRetainedGPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              let P := positionProjection Ω
              let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
              let S := retainedGMarkedDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr
                R G (2 * G) z v τ hτ
              IsTraceClass (S * projectionWord P (us.map letter)) ∧
                ‖operatorTrace (S * projectionWord P (us.map letter))‖ ≤
                  η * relativeHeatMass Ω hfinite := by
  let C := retainedGMarkedDampedTraceConstant ε a ha δ T (us.foldl RetainedGPowers.advance z) v
  let K := 2 * Real.sqrt (retainedGMarkedDampedSquareConstant ε a ha δ T z v) *
    retainedGCommutatorBudget ε a ha δ T R us
  obtain ⟨H₀, hH₀, hacc⟩ := exists_highGTwoTerm_accuracy ε C K hη
  obtain ⟨D, hD⟩ := exists_retainedGAnchored_dimension ε δ T hδ
  refine ⟨H₀, hH₀, D, ?_⟩
  intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hGn : 0 ≤ G := hH₀.trans hG
  have h2G : H₀ ≤ 2 * G := by linarith only [hG, hGn]
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    have hp' := (hD d hd).2 t hδt htT
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 1 + 800 * (ε : ℝ) ^ 2)] at hp'
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hp']
  have hw := retainedGMarkedSingleDampedWord_bound Ω hfinite hpos (hD d hd).1 ε
    ha hδ hδt htT hl hl2 hR hp r hr G (by positivity : 0 ≤ 2 * G) z v us τ hτ
  dsimp only at hw
  rw [retainedGProjectionWord_commutatorBudget ε ha hδ hδt hl hR r hr T G us] at hw
  refine ⟨hw.1, hw.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (relativeHeatMass_nonneg Ω hfinite hpos (hD d hd).1)
  simpa only [C, K, add_comm] using hacc (2 * G) h2G

end HighDimensionalNeumannPolya
