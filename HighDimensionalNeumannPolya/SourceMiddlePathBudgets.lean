module

public import HighDimensionalNeumannPolya.SourceMiddleProjectionPaths
public import HighDimensionalNeumannPolya.FiniteProjectionBudgetBounds
public import HighDimensionalNeumannPolya.CutoffPolynomialBounds

/-!
Uniform polynomial majorants for the actual selected source paths.
Source polynomial-control bounds and operator value bounds are kept
separate: the former do not grow with the layer index.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem complexSourceWordBound_le_pow {ε : ℝ≥0} {t C : ℝ} (hC : 1 ≤ C)
    (as : List (ComplexSourceFactor ε t d)) (ha : ∀ a ∈ as, a.bound ≤ C) :
    complexSourceWordBound as ≤ (2 * C) ^ as.length := by
  induction as with
  | nil => simp only [complexSourceWordBound, List.length_nil, pow_zero, le_refl]
  | cons a as ih =>
    change 2 * a.bound * complexSourceWordBound as ≤ _
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (ha a List.mem_cons_self) (by norm_num))
      (ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)))
      (complexSourceWordBound_nonneg _) (by linarith)).trans_eq (by
        simp only [List.length_cons, pow_succ]; ring)

theorem sourcePathSources_take_mem {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceProjectionPathFactor ε t d)) (n : ℕ)
    {a : SupportedComplexSourceFactor ε t d} (ha : a ∈ sourcePathSources (us.take n)) :
    a ∈ sourcePathSources us := by
  obtain ⟨u, hu, he⟩ := List.mem_filterMap.mp ha
  exact List.mem_filterMap.mpr ⟨u, List.mem_of_mem_take hu, he⟩

theorem sourcePathSources_length_le {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceProjectionPathFactor ε t d)) :
    (sourcePathSources us).length ≤ us.length :=
  List.length_filterMap_le SourceProjectionPathFactor.source us

theorem sourcePathPrefixBound_le {ε : ℝ≥0} {t C : ℝ} (hC : 1 ≤ C)
    (a : SupportedComplexSourceFactor ε t d) (ha : a.factor.bound ≤ C)
    (us : List (SourceProjectionPathFactor ε t d))
    (hu : ∀ b ∈ sourcePathSources us, b.factor.bound ≤ C) (L : ℕ)
    (hlen : us.length ≤ L) (n : ℕ) :
    complexSourceWordBound (sourcePathPrefixFactors a us n) ≤ (2 * C) ^ (L + 1) := by
  rw [sourcePathPrefixFactors_eq]
  apply (complexSourceWordBound_le_pow hC _ (by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      exact hu v (sourcePathSources_take_mem us n hv))).trans
  apply pow_le_pow_right₀ (by linarith : 1 ≤ 2 * C)
  simp only [List.length_cons, List.length_map]
  have ht : (us.take n).length ≤ us.length := by
    simp only [List.length_take]
    exact min_le_right _ _
  have hs := sourcePathSources_length_le (us.take n)
  omega

def sourceMiddleControlBudget (C : ℝ) (L : ℕ) : ℝ :=
  (2 * (2 * C) ^ (L + 1)) ^ (L + 2)

theorem sourceMiddleControlBudget_nonneg {C : ℝ} (hC : 1 ≤ C) (L : ℕ) :
    0 ≤ sourceMiddleControlBudget C L := by
  unfold sourceMiddleControlBudget
  positivity

theorem sourceMiddlePathBudget_le {ε : ℝ≥0} {t C R : ℝ}
    (hC : 1 ≤ C) (hR : 1 ≤ R) (L : ℕ)
    (a : SupportedComplexSourceFactor ε t d) (ha : a.factor.bound ≤ C)
    (before after : List (SourceProjectionPathFactor ε t d))
    (hbefore : before.length ≤ L) (hafter : after.length ≤ L)
    (hb : ∀ b ∈ sourcePathSources before, b.factor.bound ≤ C)
    (hc : ∀ b ∈ sourcePathSources after, b.factor.bound ≤ C)
    (hbl : ∀ u ∈ sourcePathLetters before, ProjectionPathValueBound R u)
    (hal : ∀ u ∈ sourcePathLetters after, ProjectionPathValueBound R u) :
    let merged := sourcePathMergedFactor a before
    let continuation := sourcePathContinuation before after
    selectedMiddlePathBudget
      (fun n => complexSourceWordBound (sourcePathPrefixFactors a before n))
      (fun n => complexSourceWordBound (sourcePathPrefixFactors merged continuation n))
      (sourcePathLetters before) (sourcePathLetters after) ≤
        4 * ((L : ℝ) + 1) * sourceMiddleControlBudget C L * R ^ (2 * L + 2) := by
  dsimp only
  let D := (2 * C) ^ (L + 1)
  have hbase : 1 ≤ 2 * C := by linarith
  have hD : 1 ≤ D := one_le_pow₀ hbase
  have hCD : C ≤ D := by
    exact (by linarith : C ≤ 2 * C).trans
      (by simpa only [pow_one] using
        (pow_le_pow_right₀ hbase (show 1 ≤ L + 1 by omega)))
  have hDD : D ≤ sourceMiddleControlBudget C L := by
    exact (by linarith : D ≤ 2 * D).trans (by
      unfold sourceMiddleControlBudget
      simpa only [D, pow_one] using
        (pow_le_pow_right₀ (show 1 ≤ 2 * D by linarith) (show 1 ≤ L + 2 by omega)))
  have hmerged : (sourcePathMergedFactor a before).factor.bound ≤ D :=
    sourcePathPrefixBound_le hC a ha before hb L hbefore before.length
  have hcont : (sourcePathContinuation before after).length ≤ L + 1 := by
    cases hp : projectionPathHasProjection (sourcePathLetters before) <;>
      simp only [sourcePathContinuation, hp, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] <;> omega
  have hcontBound : ∀ b ∈ sourcePathSources (sourcePathContinuation before after),
      b.factor.bound ≤ D := by
    rw [sourcePathContinuation_sources]
    intro b hb'
    exact (hc b hb').trans hCD
  apply selectedMiddlePathBudget_le (sourceMiddleControlBudget_nonneg hC L) hR
    (fun n => ⟨complexSourceWordBound_nonneg _,
      (sourcePathPrefixBound_le hC a ha before hb L hbefore n).trans hDD⟩)
    (fun n => ⟨complexSourceWordBound_nonneg _,
      sourcePathPrefixBound_le hD _ hmerged _ hcontBound (L + 1) hcont n⟩)
    _ _ L
  · simpa only [sourcePathLetters, List.length_map] using hbefore
  · simpa only [sourcePathLetters, List.length_map] using hafter
  · exact hbl
  · exact hal

def sourceMiddlePolynomialBudget (C : ℝ) (N L : ℕ) (M : ℝ) : ℝ :=
  4 * ((L : ℝ) + 1) * sourceMiddleControlBudget C L *
    (1 + C * (M + 3) ^ N) ^ (2 * L + 2)

theorem sourceMiddlePolynomialBudget_polynomial (C : ℝ) (N L : ℕ) :
    CutoffPolynomialBound (sourceMiddlePolynomialBudget C N L) :=
  ((CutoffPolynomialBound.const _).mul
    (((CutoffPolynomialBound.const 1).add
      ((CutoffPolynomialBound.const C).mul
        ((CutoffPolynomialBound.id.add (CutoffPolynomialBound.const 3)).pow N))).pow
          (2 * L + 2)))

theorem sourceMiddlePolynomialBudget_nonneg {C M : ℝ}
    (hC : 1 ≤ C) (hM : 0 ≤ M) (N L : ℕ) :
    0 ≤ sourceMiddlePolynomialBudget C N L M := by
  unfold sourceMiddlePolynomialBudget
  exact mul_nonneg
    (mul_nonneg (by positivity) (sourceMiddleControlBudget_nonneg hC L))
      (pow_nonneg (by positivity) _)

end HighDimensionalNeumannPolya
