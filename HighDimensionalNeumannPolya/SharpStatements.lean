module

public import HighDimensionalNeumannPolya.LipschitzGroundState

/-! Exact targets in Section 1 of the revised manuscript, the implication
from quantitative counting to the eigenvalue bound, and the low-energy case. -/

@[expose] public noncomputable section
open scoped ENNReal
namespace HighDimensionalNeumannPolya

/-- Theorem 1.1, label sharp:indices. The dimension threshold is common
to every domain and every positive integer index. -/
def SharpIndices : Prop :=
  ∃ dStar : ℕ, 2 ≤ dStar ∧ ∀ d : ℕ, dStar ≤ d → ∀ Ω : LipschitzDomain d,
    ∀ j : ℕ, 1 ≤ j →
      Ω.mu j < 4 * Real.pi ^ 2 * ((j : ℝ) / (omega d * Ω.vol)) ^ (2 / (d : ℝ))

/-- Theorem 1.2, label sharp:goal. The only parameter preceding the choice
of the dimension threshold is c ∈ (0,1). The conjunct on the right is strict. -/
def SharpGoal : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ d₀ : ℕ, 2 ≤ d₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∀ Ω : LipschitzDomain d, ∀ E : ℝ, ∀ hE : 0 < E,
      (1 + c * Ω.alpha E hE) * Ω.W E ≤ (Ω.N E : ℝ) ∧
      Ω.W E < (1 + c * Ω.alpha E hE) * Ω.W E

namespace LipschitzDomain
variable {d : ℕ} (Ω : LipschitzDomain d)

theorem W_weylEnergy (hd : 0 < d) {j : ℕ} (hj : 1 ≤ j) :
    Ω.W (weylEnergy d Ω.vol j) = (j : ℝ) := by
  rw [Ω.W_eq_weyl (weylEnergy_pos d Ω.vol_pos hj), weyl_at_weylEnergy hd Ω.vol_pos]

/-- Exact conversion at the j-th Weyl energy. -/
theorem strict_index_iff (hd : 0 < d) {j : ℕ} (hj : 1 ≤ j) :
    Ω.mu j < weylEnergy d Ω.vol j ↔
      Ω.W (weylEnergy d Ω.vol j) < (Ω.N (weylEnergy d Ω.vol j) : ℝ) := by
  rw [Ω.mu_lt_iff_lt_N hd j (weylEnergy_pos d Ω.vol_pos hj), Ω.W_weylEnergy hd hj,
    Nat.cast_lt]

/-- Low energies are covered by the constant mode, without a dimension threshold. -/
theorem count_gain_of_small_W (hd : 0 < d) {c E : ℝ} (hc : 0 < c)
    (hE : 0 < E) (hw : (1+c) * Ω.W E ≤ 1) :
    (1 + c * Ω.alpha E hE) * Ω.W E ≤ (Ω.N E : ℝ) ∧
    Ω.W E < (1 + c * Ω.alpha E hE) * Ω.W E := by
  refine ⟨?_, Ω.W_strict_gain hd hc hE⟩
  have hα := Ω.alpha_lt_one hE
  have hm : c * Ω.alpha E hE ≤ c :=
    mul_le_of_le_one_right hc.le hα.le
  have hN : (1 : ℝ) ≤ Ω.N E := by exact_mod_cast Ω.one_le_N hd hE
  exact (mul_le_mul_of_nonneg_right (add_le_add_right hm 1) (Ω.W_pos hE).le).trans
    (hw.trans hN)

end LipschitzDomain

/-- The proof in Section 1 uses a single value c = 1/2 for every index. -/
theorem sharpIndices_of_sharpGoal : SharpGoal → SharpIndices := by
  intro h
  obtain ⟨d₀, hd₀, bound⟩ := h (1/2) (by norm_num) (by norm_num)
  refine ⟨d₀, hd₀, fun d hd Ω j hj => ?_⟩
  apply (Ω.strict_index_iff (by omega) hj).mpr
  obtain ⟨hcount, hstrict⟩ := bound d hd Ω _ (weylEnergy_pos d Ω.vol_pos hj)
  exact hstrict.trans_le hcount

end HighDimensionalNeumannPolya
