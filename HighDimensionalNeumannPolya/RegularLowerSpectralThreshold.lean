module

public import HighDimensionalNeumannPolya.NuclearRealSpectralSeparation
public import HighDimensionalNeumannPolya.ComplementarySpectralGap
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
A positive threshold, including one that is itself an eigenvalue,
admits an arbitrarily close lower regular threshold selecting exactly
the real spectrum at or above the original threshold. The resulting
actual finite upper projection has a complement free of the original
logarithmic cut.
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_regularLowerSpectralThreshold (A : TraceOperator H H)
    (hA : IsSelfAdjoint A.operator) {a Λ : ℝ} (ha : 0 < a) (haΛ : a < Λ) :
    ∃ ρ : ℝ, a < ρ ∧ ρ < Λ ∧ (ρ : ℂ) ∉ spectrum ℂ A.operator ∧
      ∀ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ A.operator → (ρ < μ ↔ Λ ≤ μ) := by
  let S : Set ℝ := {μ | a < μ ∧ μ < Λ ∧ (μ : ℂ) ∈ spectrum ℂ A.operator}
  have hS : S.Finite := (A.traceClass.real_spectrum_above_finite hA ha).subset
    (fun _ h => ⟨h.1, h.2.2⟩)
  let T : Set ℝ := insert a S
  have hT : T.Finite := hS.insert a
  have hn : T.Nonempty := ⟨a, mem_insert _ _⟩
  have hmax := hn.isGreatest_csSup hT
  have hM : sSup T < Λ := by
    rcases hmax.1 with h | h
    · rw [h]; exact haΛ
    · exact h.2.1
  have haM : a ≤ sSup T := hmax.2 (mem_insert _ _)
  let ρ := (sSup T + Λ) / 2
  have hMρ : sSup T < ρ := by dsimp only [ρ]; linarith only [hM]
  have hρΛ : ρ < Λ := by dsimp only [ρ]; linarith only [hM]
  have haρ : a < ρ := haM.trans_lt hMρ
  have hreg : (ρ : ℂ) ∉ spectrum ℂ A.operator := by
    intro h
    have hmem : ρ ∈ T := mem_insert_of_mem _ ⟨haρ, hρΛ, h⟩
    exact not_le_of_gt hMρ (hmax.2 hmem)
  refine ⟨ρ, haρ, hρΛ, hreg, fun μ hμ => ⟨?_, fun h => hρΛ.trans_le h⟩⟩
  intro hρμ
  by_contra hn
  have hμΛ : μ < Λ := lt_of_not_ge hn
  have hmem : μ ∈ T := mem_insert_of_mem _ ⟨haρ.trans hρμ, hμΛ, hμ⟩
  exact not_le_of_gt (hMρ.trans hρμ) (hmax.2 hmem)

theorem exists_inclusiveThresholdSpectralCircle (A : TraceOperator H H)
    (hA : IsSelfAdjoint A.operator) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ (ρ : ℝ) (c : ℂ) (R : ℝ), 0 < ρ ∧ ρ < Λ ∧
      (ρ : ℂ) ∉ spectrum ℂ A.operator ∧ 0 < R ∧
      (0 : ℂ) ∉ Metric.closedBall c R ∧
      (∀ z ∈ Metric.sphere c R, z ∈ resolventSet ℂ A.operator) ∧
      (∀ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ A.operator →
        ((μ : ℂ) ∈ Metric.ball c R ↔ Λ ≤ μ)) := by
  obtain ⟨ρ, hhalf, hρΛ, hreg, hselect⟩ :=
    exists_regularLowerSpectralThreshold A hA (half_pos hΛ) (half_lt_self hΛ)
  have hρ : 0 < ρ := (half_pos hΛ).trans hhalf
  obtain ⟨c, R, hR, hzero, hcircle, hinside⟩ :=
    exists_realThresholdSpectralCircle A.operator hA hρ hreg
  exact ⟨ρ, c, R, hρ, hρΛ, hreg, hR, hzero, hcircle,
    fun μ hμ => (hinside μ hμ).trans (hselect μ hμ)⟩

theorem lowerThresholdComplement_not_mem_spectrum (A : TraceOperator H H)
    (hA : IsSelfAdjoint A.operator) {ρ Λ μ : ℝ}
    (hρ : 0 < ρ) (hρΛ : ρ ≤ Λ)
    (hreg : (ρ : ℂ) ∉ spectrum ℂ A.operator) (hμ : Λ ≤ μ) :
    (μ : ℂ) ∉ spectrum ℂ (upperSpectralComplement A ρ).operator :=
  upperSpectralComplement_not_mem_spectrum A hA hρ hreg (hρΛ.trans hμ)

theorem lowerThresholdComplement_log_segment (A : TraceOperator H H)
    (hA : IsSelfAdjoint A.operator) {ρ Λ : ℝ}
    (hρ : 0 < ρ) (hρΛ : ρ ≤ Λ)
    (hreg : (ρ : ℂ) ∉ spectrum ℂ A.operator) :
    ∀ q ∈ Icc (0 : ℝ) 1, IsUnit (1 - (q : ℂ) •
      ((Λ⁻¹ : ℂ) • (upperSpectralComplement A ρ).operator)) := by
  have hΛ : 0 < Λ := hρ.trans_le hρΛ
  intro q hq
  by_cases hq₀ : q = 0
  · simp only [hq₀, Complex.ofReal_zero, zero_smul, sub_zero, isUnit_one]
  have hqpos : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hq₀)
  have hΛq : Λ ≤ Λ / q := (le_div_iff₀ hqpos).mpr
    (mul_le_of_le_one_right hΛ.le hq.2)
  have hne : ((Λ / q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hΛ.trans_le hΛq).ne'
  have hu := spectrum.notMem_iff.mp
    (lowerThresholdComplement_not_mem_spectrum A hA hρ hρΛ hreg hΛq)
  have he : (1 - (q : ℂ) • ((Λ⁻¹ : ℂ) • (upperSpectralComplement A ρ).operator)) =
      ((Λ / q : ℝ) : ℂ)⁻¹ •
        (algebraMap ℂ (H →L[ℂ] H) ((Λ / q : ℝ) : ℂ) -
          (upperSpectralComplement A ρ).operator) := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]
    rw [inv_mul_cancel₀ hne, one_smul, Complex.ofReal_div, inv_div, div_eq_mul_inv]
  rw [he, Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hne)).map
    (algebraMap ℂ (H →L[ℂ] H))).mul hu

end HighDimensionalNeumannPolya
