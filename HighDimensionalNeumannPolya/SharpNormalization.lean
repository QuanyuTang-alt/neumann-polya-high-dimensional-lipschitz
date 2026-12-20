module

public import HighDimensionalNeumannPolya.SharpStatements
public import HighDimensionalNeumannPolya.LipschitzSobolevDilation

/-! Exact scaling and uniform quantifiers from Sections 1 and 15. -/

@[expose] public noncomputable section

open Filter
namespace HighDimensionalNeumannPolya
namespace LipschitzDomain

variable {d : ℕ} (Ω : LipschitzDomain d)

theorem mu_dilate (hd : 0 < d) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    (Ω.dilate hs).mu j = Ω.mu j / s^2 := by
  have h (t : ℝ) (ht : 0 < t) :
      (Ω.dilate hs).mu j < t ↔ Ω.mu j / s^2 < t := by
    rw [(Ω.dilate hs).mu_lt_iff_lt_N hd j ht, Ω.N_dilate hd hs ht,
      ← Ω.mu_lt_iff_lt_N hd j (by positivity : 0 < s^2 * t), div_lt_iff₀ (by positivity),
      mul_comm (s^2)]
  apply le_antisymm
  · by_contra! hlt
    have ht := lt_of_le_of_lt (div_nonneg (Ω.mu_nonneg hd j) (sq_nonneg s)) hlt
    exact (lt_irrefl _) ((h _ ht).mpr hlt)
  · by_contra! hlt
    have ht := lt_of_le_of_lt ((Ω.dilate hs).mu_nonneg hd j) hlt
    exact (lt_irrefl _) ((h _ ht).mp hlt)

/-- Label sharp:scale, with the time of the whole-space heat flow transported
together with the two spectral quantities. -/
theorem scale (hd : 0 < d) {E p : ℝ} (hE : 0 < E) (hp : 0 < p) :
    let s := Real.sqrt (E / p)
    let U := Ω.dilate (show 0 < s from Real.sqrt_pos.2 (div_pos hE hp))
    U.N p = Ω.N E ∧ U.W p = Ω.W E ∧ U.alpha p hp = Ω.alpha E hE := by
  dsimp only
  have hs := Real.sqrt_pos.mpr (div_pos hE hp)
  have hse : Real.sqrt (E / p) ^ 2 * p = E := by
    rw [Real.sq_sqrt (div_pos hE hp).le, div_mul_cancel₀ _ hp.ne']
  refine ⟨(Ω.N_dilate hd hs hp).trans (congrArg Ω.N hse),
    (Ω.W_dilate hs hp).trans (congrArg Ω.W hse), (Ω.alpha_dilate hs hp).trans ?_⟩
  exact (show ∀ a b : ℝ, ∀ ha : 0 < a, ∀ hb : 0 < b, a = b →
    Ω.alpha a ha = Ω.alpha b hb from by intros a b ha hb he; cases he; rfl) _ _ _ _ hse

end LipschitzDomain

/-- A varying dimension and a domain, evaluated at p = d/2. -/
structure NormalizedDomain where
  d : ℕ
  hd : 2 ≤ d
  Ω : LipschitzDomain d

namespace NormalizedDomain
variable (X : NormalizedDomain)

theorem dim_pos : 0 < X.d := lt_of_lt_of_le (by decide) X.hd
def p : ℝ := (X.d : ℝ) / 2

theorem p_pos : 0 < X.p := div_pos (by exact_mod_cast X.dim_pos) (by norm_num)

def W : ℝ := X.Ω.W X.p
def N : ℝ := X.Ω.N X.p
def alpha : ℝ := X.Ω.alpha X.p X.p_pos
def B : ℝ := X.W * X.alpha

theorem W_pos : 0 < X.W := X.Ω.W_pos X.p_pos
theorem alpha_pos : 0 < X.alpha := X.Ω.alpha_pos X.dim_pos X.p_pos
theorem alpha_lt_one : X.alpha < 1 := X.Ω.alpha_lt_one X.p_pos
theorem B_pos : 0 < X.B := mul_pos X.W_pos X.alpha_pos
theorem B_lt_W : X.B < X.W := mul_lt_of_lt_one_right X.W_pos X.alpha_lt_one

/-- Relative excess, keeping B = Wα in the denominator even for small heat loss. -/
def excess : ℝ := (X.N - X.W) / X.B

theorem le_excess_iff (c : ℝ) : c ≤ X.excess ↔ X.W + c * X.B ≤ X.N := by
  rw [excess, le_div_iff₀ X.B_pos]
  constructor <;> intro h <;> linarith

theorem le_excess_iff_gain (c : ℝ) :
    c ≤ X.excess ↔ (1 + c * X.alpha) * X.W ≤ X.N := by
  rw [X.le_excess_iff, B]
  ring_nf

theorem scale_to_normalized {d : ℕ} (hd : 2 ≤ d) (Ω : LipschitzDomain d) {E : ℝ}
    (hE : 0 < E) :
    ∃ X : NormalizedDomain, X.d = d ∧ X.N = (Ω.N E : ℝ) ∧
      X.W = Ω.W E ∧ X.alpha = Ω.alpha E hE := by
  have hp : 0 < (d : ℝ) / 2 := by
    have : 0 < d := by omega
    positivity
  obtain ⟨hn, hw, ha⟩ := Ω.scale (by omega) hE hp
  exact ⟨⟨d, hd, Ω.dilate (Real.sqrt_pos.mpr (div_pos hE hp))⟩, rfl,
    congrArg (fun n : ℕ => (n : ℝ)) hn, hw, ha⟩

end NormalizedDomain

/-- Uniformity in dimension is equivalent to a statement about normalized
domains alone, with the same c on both sides. -/
theorem sharpGoal_iff_uniform_excess :
    SharpGoal ↔ ∀ c : ℝ, 0 < c → c < 1 → ∃ D : ℕ, 2 ≤ D ∧
      ∀ X : NormalizedDomain, D ≤ X.d → c ≤ X.excess := by
  constructor
  · intro h c hc hc1
    obtain ⟨D, hD, h⟩ := h c hc hc1
    exact ⟨D, hD, fun X hX =>
      (X.le_excess_iff_gain c).mpr (h X.d hX X.Ω X.p X.p_pos).1⟩
  · intro h c hc hc1
    obtain ⟨D, hD, h⟩ := h c hc hc1
    refine ⟨D, hD, fun d hd Ω E hE => ⟨?_, Ω.W_strict_gain (by omega) hc hE⟩⟩
    obtain ⟨X, hXd, hn, hw, ha⟩ := NormalizedDomain.scale_to_normalized (hD.trans hd) Ω hE
    rw [← hn, ← hw, ← ha]
    exact (X.le_excess_iff_gain c).mp (h X (by omega))

/-- A failure supplies a single c and one sequence of domains shared by
both moment bounds, with strictly increasing dimension after extraction
if needed. No uniform lower bound on α is assumed. -/
theorem sharpGoal_iff_no_counterexample_sequence :
    SharpGoal ↔ ¬ ∃ (c : ℝ) (X : ℕ → NormalizedDomain), 0 < c ∧ c < 1 ∧
      Tendsto (fun n => (X n).d) atTop atTop ∧ ∀ n, (X n).excess < c := by
  rw [sharpGoal_iff_uniform_excess]
  constructor
  · rintro h ⟨c, X, hc, hc1, hd, he⟩
    obtain ⟨D, _, hD⟩ := h c hc hc1
    obtain ⟨n, hn⟩ := (hd.eventually (eventually_ge_atTop D)).exists
    exact (he n).not_ge (hD (X n) hn)
  · intro h
    by_contra! hf
    obtain ⟨c, hc, hc1, hbad⟩ := hf
    choose X hd he using fun n : ℕ => hbad (n+2) (by omega)
    refine h ⟨c, X, hc, hc1, tendsto_atTop.2 (fun k => ?_), he⟩
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (hn.trans (Nat.le_add_right n 2)).trans (hd n)

end HighDimensionalNeumannPolya
