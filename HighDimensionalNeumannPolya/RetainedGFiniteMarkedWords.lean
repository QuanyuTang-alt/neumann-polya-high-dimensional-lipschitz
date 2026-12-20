module

public import HighDimensionalNeumannPolya.RetainedGClosedWordTail

/-!
One angular cutoff and one dimension for a finite weighted family of
literal closed words with one mark. Each word keeps its actual marked
coefficient, kernel kind, and entire remaining mixed word.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

structure RetainedGMarkedClosedWord where
  marked : RetainedGPowers
  kind : RadialKernelKind
  remaining : List RetainedGKernelLetter

variable {d : ℕ}

def retainedGFiniteMarkedRelativeTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G H : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (ws : List (ℂ × RetainedGMarkedClosedWord)) : ℂ :=
  (ws.map (fun w => w.1 * retainedGMarkedClosedRelativeTrace Ω ε ha hδ hδt hl hR r hr
    G H w.2.marked w.2.kind τ hτ w.2.remaining)).sum

theorem exists_retainedGFiniteMarkedWords_tail_accuracy (ε : ℝ≥0)
    {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R)
    (τ : ℝ≥0) (hτ : 0 < τ) (ws : List (ℂ × RetainedGMarkedClosedWord))
    (hws : ∀ w ∈ ws, w.2.remaining ≠ []) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ‖retainedGFiniteMarkedRelativeTrace Ω ε ha hδ hδt hl hR r hr
                G (2 * G) τ hτ ws‖ ≤ η * relativeHeatMass Ω hfinite := by
  induction ws generalizing η with
  | nil =>
    refine ⟨0, le_rfl, 4, ?_⟩
    intro G _ d hd Ω hfinite hpos t _ _ l _ _ r _
    exact (by
      change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg hη.le (relativeHeatMass_nonneg Ω hfinite hpos hd))
  | cons w ws ih =>
    let ζ := η / (2 * (‖w.1‖ + 1))
    have hζ : 0 < ζ := div_pos hη (by positivity)
    obtain ⟨GS, hGS, DS, hDS⟩ := exists_retainedGMarkedClosedWord_tail_accuracy ε
      ha hδ hR w.2.marked w.2.kind τ hτ w.2.remaining (hws w List.mem_cons_self) hζ
    obtain ⟨GT, hGT, DT, hDT⟩ := ih (fun u hu => hws u (List.mem_cons_of_mem w hu)) (half_pos hη)
    refine ⟨max GS GT, hGS.trans (le_max_left _ _), max 4 (max DS DT), ?_⟩
    intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
    have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
    have hds : DS ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
    have hdt : DT ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
    have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
    have hs := (hDS G ((le_max_left _ _).trans hG) d hds Ω hfinite hpos t hδt htT l hl hl2 r hr).2
    have ht := hDT G ((le_max_right _ _).trans hG) d hdt Ω hfinite hpos t hδt htT l hl hl2 r hr
    have hcoef : ‖w.1‖ * ζ ≤ η / 2 := by
      have hp : 0 < ‖w.1‖ + 1 := by positivity
      dsimp only [ζ]
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      calc
        _ = ‖w.1‖ / (‖w.1‖ + 1) * η := by field_simp
        _ ≤ 1 * η := mul_le_mul_of_nonneg_right
          ((div_le_one hp).mpr (by linarith only [le_refl ‖w.1‖])) hη.le
        _ = η := one_mul η
    change ‖w.1 * retainedGMarkedClosedRelativeTrace Ω ε ha hδ hδt hl hR r hr G (2 * G)
      w.2.marked w.2.kind τ hτ w.2.remaining +
        retainedGFiniteMarkedRelativeTrace Ω ε ha hδ hδt hl hR r hr G (2 * G) τ hτ ws‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    calc
      _ ≤ ‖w.1‖ * (ζ * relativeHeatMass Ω hfinite) + (η / 2) * relativeHeatMass Ω hfinite :=
        add_le_add (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) ht
      _ = (‖w.1‖ * ζ) * relativeHeatMass Ω hfinite + (η / 2) * relativeHeatMass Ω hfinite := by ring
      _ ≤ (η / 2) * relativeHeatMass Ω hfinite + (η / 2) * relativeHeatMass Ω hfinite :=
        add_le_add (mul_le_mul_of_nonneg_right hcoef hB) le_rfl
      _ = _ := by ring

end HighDimensionalNeumannPolya
