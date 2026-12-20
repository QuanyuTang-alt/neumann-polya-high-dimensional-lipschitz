module

public import HighDimensionalNeumannPolya.SelectedMiddleProjectionPaths
public import HighDimensionalNeumannPolya.PrefixProjectionWords

/-!
Bounds for the finite budgets in selected projection reductions.
The constants involve the number of letters and their value bounds,
and do not involve a domain or an ambient dimension.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def ProjectionPathValueBound (R : ℝ) : ProjectionPathFactor H → Prop
  | .letter u => (u.bound : ℝ) ≤ R
  | .projection => True

theorem projectionPathProductBudget_le_pow {R : ℝ} (hR : 1 ≤ R)
    (us : List (ProjectionPathFactor H))
    (hu : ∀ u ∈ us, ProjectionPathValueBound R u) :
    projectionPathProductBudget us ≤ R ^ us.length := by
  induction us with
  | nil => simp only [projectionPathProductBudget, List.length_nil, pow_zero, le_refl]
  | cons u us ih =>
    have ht := ih (fun v hv => hu v (List.mem_cons_of_mem _ hv))
    cases u with
    | letter u =>
      exact (mul_le_mul (hu _ List.mem_cons_self) ht
        (projectionPathProductBudget_nonneg _) (by linarith)).trans_eq (by
          simp only [List.length_cons, pow_succ]; ring)
    | projection =>
      exact ht.trans (by
        simp only [List.length_cons, pow_succ]
        exact le_mul_of_one_le_right (pow_nonneg (by linarith) _) hR)

theorem markedPathLeftBudget_le {C : ℕ → ℝ} {D R : ℝ}
    (hD : 0 ≤ D) (hR : 1 ≤ R) (hC : ∀ n, 0 ≤ C n ∧ C n ≤ D)
    (us : List (ProjectionPathFactor H))
    (hu : ∀ u ∈ us, ProjectionPathValueBound R u) (k : ℕ) :
    markedPathLeftBudget C k us ≤ (us.length : ℝ) * D * R ^ us.length := by
  induction us generalizing k with
  | nil => simp only [markedPathLeftBudget, List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | cons u us ih =>
    have hut : ∀ v ∈ us, ProjectionPathValueBound R v :=
      fun v hv => hu v (List.mem_cons_of_mem _ hv)
    have ht := ih hut (k + 1)
    have hp := projectionPathProductBudget_le_pow hR us hut
    have he : R ^ us.length ≤ R ^ (us.length + 1) :=
      pow_le_pow_right₀ hR (by omega)
    cases u with
    | letter u =>
      change markedPathLeftBudget C (k + 1) us ≤ _
      apply ht.trans
      apply (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith : (us.length : ℝ) ≤ ((.letter u :: us).length : ℝ)) hD)
        (pow_nonneg (by linarith) _)).trans
      exact mul_le_mul_of_nonneg_left he (by positivity)
    | projection =>
      change markedPathLeftBudget C (k + 1) us + C k * projectionPathProductBudget us ≤ _
      have hm := mul_le_mul (hC k).2 hp (projectionPathProductBudget_nonneg _) hD
      apply (add_le_add ht hm).trans
      calc
        (us.length : ℝ) * D * R ^ us.length + D * R ^ us.length =
            ((.projection :: us).length : ℝ) * D * R ^ us.length := by
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem markedPathRightBudget_le {C : ℕ → ℝ} {D R : ℝ}
    (hD : 0 ≤ D) (hR : 1 ≤ R) (hC : ∀ n, 0 ≤ C n ∧ C n ≤ D)
    (us : List (ProjectionPathFactor H))
    (hu : ∀ u ∈ us, ProjectionPathValueBound R u) (k : ℕ) :
    markedPathRightBudget C k us ≤ 2 * (us.length : ℝ) * D * R ^ us.length := by
  induction us generalizing k with
  | nil => simp only [markedPathRightBudget, List.length_nil, Nat.cast_zero, mul_zero,
      zero_mul, le_refl]
  | cons u us ih =>
    have hut : ∀ v ∈ us, ProjectionPathValueBound R v :=
      fun v hv => hu v (List.mem_cons_of_mem _ hv)
    have ht := ih hut (k + 1)
    have hp := projectionPathProductBudget_le_pow hR us hut
    have he : R ^ us.length ≤ R ^ (us.length + 1) :=
      pow_le_pow_right₀ hR (by omega)
    cases u with
    | letter u =>
      change markedPathRightBudget C (k + 1) us ≤ _
      apply ht.trans
      apply (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith : 2 * (us.length : ℝ) ≤ 2 * ((.letter u :: us).length : ℝ)) hD)
        (pow_nonneg (by linarith) _)).trans
      exact mul_le_mul_of_nonneg_left he (by positivity)
    | projection =>
      change markedPathRightBudget C (k + 1) us + C k * projectionPathProductBudget us +
        C (k + 1 + us.length) ≤ _
      have hm := mul_le_mul (hC k).2 hp (projectionPathProductBudget_nonneg _) hD
      have hlast : C (k + 1 + us.length) ≤ D * R ^ us.length :=
        (hC _).2.trans (le_mul_of_one_le_right hD (one_le_pow₀ hR))
      apply (add_le_add (add_le_add ht hm) hlast).trans
      calc
        2 * (us.length : ℝ) * D * R ^ us.length + D * R ^ us.length + D * R ^ us.length =
            2 * ((.projection :: us).length : ℝ) * D * R ^ us.length := by
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem selectedMiddlePathBudget_le {Cleft Cright : ℕ → ℝ} {D R : ℝ}
    (hD : 0 ≤ D) (hR : 1 ≤ R)
    (hleft : ∀ n, 0 ≤ Cleft n ∧ Cleft n ≤ D)
    (hright : ∀ n, 0 ≤ Cright n ∧ Cright n ≤ D)
    (before after : List (ProjectionPathFactor H)) (L : ℕ)
    (hbefore : before.length ≤ L) (hafter : after.length ≤ L)
    (hbl : ∀ u ∈ before, ProjectionPathValueBound R u)
    (hal : ∀ u ∈ after, ProjectionPathValueBound R u) :
    selectedMiddlePathBudget Cleft Cright before after ≤
      4 * ((L : ℝ) + 1) * D * R ^ (2 * L + 2) := by
  have hRn : 0 ≤ R := by linarith
  have hRpow : 1 ≤ R ^ (2 * L + 2) := one_le_pow₀ hR
  have hprod : projectionPathProductBudget after ≤ R ^ L :=
    (projectionPathProductBudget_le_pow hR after hal).trans
      (pow_le_pow_right₀ hR hafter)
  have hleft' : markedPathLeftBudget Cleft 0 before ≤ (L : ℝ) * D * R ^ L := by
    apply (markedPathLeftBudget_le hD hR hleft before hbl 0).trans
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hbefore) hD)
      (pow_le_pow_right₀ hR hbefore) (pow_nonneg hRn _) (by positivity)
  have hlen : (selectedPathContinuation before after).length ≤ L + 1 := by
    cases hp : projectionPathHasProjection before <;>
      simp only [selectedPathContinuation, hp, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] <;> omega
  have hal' : ∀ u ∈ selectedPathContinuation before after, ProjectionPathValueBound R u := by
    cases hp : projectionPathHasProjection before <;>
      simp only [selectedPathContinuation, hp, Bool.false_eq_true, ↓reduceIte]
    · exact hal
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · trivial
      · exact hal u hu
  have hright' :
      markedPathRightBudget Cright 0 (selectedPathContinuation before after) ≤
        2 * ((L : ℝ) + 1) * D * R ^ (L + 1) := by
    apply (markedPathRightBudget_le hD hR hright _ hal' 0).trans
    have hn : ((selectedPathContinuation before after).length : ℝ) ≤ (L : ℝ) + 1 := by
      exact_mod_cast hlen
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hD)
      (pow_le_pow_right₀ hR hlen) (pow_nonneg hRn _) (by positivity)
  unfold selectedMiddlePathBudget
  apply (add_le_add
    (mul_le_mul hprod hleft' (markedPathLeftBudget_nonneg _ (fun n => (hleft n).1) _ _)
      (pow_nonneg hRn _)) hright').trans
  have he₂ : R ^ L * R ^ L ≤ R ^ (2 * L + 2) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hR (by omega)
  have he₁ : R ^ (L + 1) ≤ R ^ (2 * L + 2) :=
    pow_le_pow_right₀ hR (by omega)
  calc
    R ^ L * ((L : ℝ) * D * R ^ L) + 2 * ((L : ℝ) + 1) * D * R ^ (L + 1) =
        (L : ℝ) * D * (R ^ L * R ^ L) +
          2 * ((L : ℝ) + 1) * D * R ^ (L + 1) := by ring
    _ ≤ (L : ℝ) * D * R ^ (2 * L + 2) +
          2 * ((L : ℝ) + 1) * D * R ^ (2 * L + 2) :=
      add_le_add (mul_le_mul_of_nonneg_left he₂ (by positivity))
        (mul_le_mul_of_nonneg_left he₁ (by positivity))
    _ ≤ _ := by
      have hn : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
      have hp : 0 ≤ D * R ^ (2 * L + 2) := mul_nonneg hD (zero_le_one.trans hRpow)
      nlinarith only [hn, hp]

theorem projectionProductBudget_le_pow {R : ℝ} (hR : 1 ≤ R)
    (us : List (ProjectionLetter H)) (hu : ∀ u ∈ us, (u.bound : ℝ) ≤ R) :
    projectionProductBudget us ≤ R ^ us.length := by
  induction us with
  | nil => simp only [projectionProductBudget, List.length_nil, pow_zero, le_refl]
  | cons u us ih =>
    exact (mul_le_mul (hu _ List.mem_cons_self)
      (ih (fun v hv => hu v (List.mem_cons_of_mem _ hv)))
      (projectionProductBudget_nonneg _) (by linarith)).trans_eq (by
        simp only [List.length_cons, pow_succ]; ring)

theorem prefixTraceBudget_le {α β : Type*} (advance : α → β → α)
    (C : α → ℝ) (letter : β → ProjectionLetter H) {D Q R : ℝ}
    (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hR : 1 ≤ R)
    (hC : ∀ z, 0 ≤ C z ∧ C z ≤ D) (us : List β)
    (hu : ∀ u ∈ us, ((letter u).bound : ℝ) ≤ R ∧
      ((letter u).commutatorBound : ℝ) ≤ Q) (z : α) :
    prefixTraceBudget advance C letter z us ≤ (us.length : ℝ) * D * Q * R ^ us.length := by
  induction us generalizing z with
  | nil => simp only [prefixTraceBudget, List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | cons u us ih =>
    have hut := fun v hv => hu v (List.mem_cons_of_mem u hv)
    have hp := projectionProductBudget_le_pow hR (us.map letter) (by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact (hut w hw).1)
    rw [List.length_map] at hp
    have hm := mul_le_mul (mul_le_mul (hC z).2 (hu u List.mem_cons_self).2
      (letter u).commutatorBound.coe_nonneg hD) hp (projectionProductBudget_nonneg _) (by positivity)
    change C z * (letter u).commutatorBound * projectionProductBudget (us.map letter) +
      prefixTraceBudget advance C letter (advance z u) us ≤ _
    apply (add_le_add hm (ih hut _)).trans
    calc
      D * Q * R ^ us.length + (us.length : ℝ) * D * Q * R ^ us.length =
          ((u :: us).length : ℝ) * D * Q * R ^ us.length := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hR (by simp only [List.length_cons]; omega)) (by positivity)

end HighDimensionalNeumannPolya
