module

public import HighDimensionalNeumannPolya.EnvelopedScalarProductApproximation
public import HighDimensionalNeumannPolya.RetainedCoefficientApproximation

/-!
Actual finite separated approximation with the original compact radial,
angular and parameter envelopes. A smooth reciprocal extension agrees
with the true denominator on its admissible positive range.
-/

@[expose] public noncomputable section

open Set
open scoped Polynomial ContDiff

namespace HighDimensionalNeumannPolya

def inversePowerExtension (δ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x / δ - 1) * inversePowerProfile j x

theorem inversePowerExtension_zero {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ δ / 2) (j : ℕ) :
    inversePowerExtension δ j x = 0 := by
  have ht : 2 * x / δ - 1 ≤ 0 := by
    have h := (div_le_iff₀ hδ).mpr (by linarith only [hx] : 2 * x ≤ 1 * δ)
    linarith only [h]
  rw [inversePowerExtension, Real.smoothTransition.zero_of_nonpos ht, zero_mul]

theorem inversePowerExtension_eq {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (j : ℕ) :
    inversePowerExtension δ j x = inversePowerProfile j x := by
  have ht : 1 ≤ 2 * x / δ - 1 := by
    have h := (le_div_iff₀ hδ).mpr (by linarith only [hx] : 2 * δ ≤ 2 * x)
    linarith only [h]
  rw [inversePowerExtension, Real.smoothTransition.one_of_one_le ht, one_mul]

theorem contDiff_inversePowerExtension {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    ContDiff ℝ ∞ (inversePowerExtension δ j) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds (by positivity : (0 : ℝ) < δ / 2)] with y hy
    exact inversePowerExtension_zero hδ hy.le j
  · exact (((Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp x
      (by fun_prop))).mul ((contDiffAt_inv ℝ hx).pow j)

def separatedScalarEnvelope (u : CompactRadialProfile) (a θ : CompactSmoothPairProfile)
    (v : Fin 5 → ℝ) : ℝ :=
  u.profile (v 0) * a.profile (v 1, v 2) * θ.profile (v 3, v 4)

theorem contDiff_separatedScalarEnvelope (u : CompactRadialProfile)
    (a θ : CompactSmoothPairProfile) :
    ContDiff ℝ ∞ (separatedScalarEnvelope u a θ) :=
  ((u.smooth.comp (retainedScalarProjection 0).contDiff).mul
    (a.smooth.comp ((retainedScalarProjection 1).contDiff.prodMk
      (retainedScalarProjection 2).contDiff))).mul
      (θ.smooth.comp ((retainedScalarProjection 3).contDiff.prodMk
        (retainedScalarProjection 4).contDiff))

theorem hasCompactSupport_separatedScalarEnvelope (u : CompactRadialProfile)
    (a θ : CompactSmoothPairProfile) :
    HasCompactSupport (separatedScalarEnvelope u a θ) := by
  obtain ⟨Ru, hRu, hu⟩ := u.compact.exists_pos_le_norm
  obtain ⟨Ra, hRa, ha⟩ := a.compact.exists_pos_le_norm
  obtain ⟨Rθ, hRθ, hθ⟩ := θ.compact.exists_pos_le_norm
  let B := Ru + Ra + Rθ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have huB : Ru ≤ B := by dsimp only [B]; linarith only [hRa, hRθ]
  have haB : Ra ≤ B := by dsimp only [B]; linarith only [hRu, hRθ]
  have hθB : Rθ ≤ B := by dsimp only [B]; linarith only [hRu, hRa]
  have hs : Function.support (separatedScalarEnvelope u a θ) ⊆
      Metric.closedBall (0 : Fin 5 → ℝ) B := by
    intro v hv
    have hne : u.profile (v 0) * a.profile (v 1, v 2) * θ.profile (v 3, v 4) ≠ 0 := hv
    obtain ⟨hneua, hneθ⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨hneu, hnea⟩ := mul_ne_zero_iff.mp hneua
    have huR : ‖v 0‖ < Ru := lt_of_not_ge (fun h => hneu (hu _ h))
    have haR : ‖(v 1, v 2)‖ < Ra := lt_of_not_ge (fun h => hnea (ha _ h))
    have hθR : ‖(v 3, v 4)‖ < Rθ := lt_of_not_ge (fun h => hneθ (hθ _ h))
    change dist v 0 ≤ B
    rw [dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    fin_cases i
    · exact huR.le.trans huB
    · exact (norm_fst_le (v 1, v 2)).trans (haR.le.trans haB)
    · exact (norm_snd_le (v 1, v 2)).trans (haR.le.trans haB)
    · exact (norm_fst_le (v 3, v 4)).trans (hθR.le.trans hθB)
    · exact (norm_snd_le (v 3, v 4)).trans (hθR.le.trans hθB)
  exact (isCompact_closedBall (0 : Fin 5 → ℝ) B).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal hs Metric.isClosed_closedBall)

def separatedScalarSum (as : List SeparatedScalarProfile) (v : Fin 5 → ℝ) : ℝ :=
  (as.map (fun a => a.value v)).sum

theorem contDiff_separatedScalarSum (as : List SeparatedScalarProfile) :
    ContDiff ℝ ∞ (separatedScalarSum as) := by
  induction as with
  | nil => exact contDiff_const
  | cons a as ih =>
    change ContDiff ℝ ∞ (fun v => a.value v + separatedScalarSum as v)
    exact (contDiff_separatedScalarEnvelope a.radial a.angular a.parameter).add ih

theorem separatedScalarSum_polynomial (u : CompactRadialProfile)
    (a θ : CompactSmoothPairProfile) (q r : ℝ[X]) :
    separatedScalarSum (separatedPolynomialProfiles (retainedSeparatedPolynomial q r) u a θ) =
      envelopedRetainedScalarProduct (separatedScalarEnvelope u a θ) q.eval r.eval := by
  funext v
  rw [separatedScalarSum, separatedPolynomialProfiles_retained_sum]
  rfl

theorem exists_compactSeparated_C1_approximation (u : CompactRadialProfile)
    (a θ : CompactSmoothPairProfile) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {η : ℝ} (hη : 0 < η) :
    ∃ as : List SeparatedScalarProfile, ∀ v : Fin 5 → ℝ,
      |separatedScalarSum as v -
          envelopedRetainedScalarProduct (separatedScalarEnvelope u a θ) f g v| ≤ η ∧
        ‖fderiv ℝ (fun w => separatedScalarSum as w -
            envelopedRetainedScalarProduct (separatedScalarEnvelope u a θ) f g w) v‖ ≤ η := by
  obtain ⟨q, r, hqr⟩ := exists_envelopedRetainedScalarProduct_C1_approximation
    (contDiff_separatedScalarEnvelope u a θ) (hasCompactSupport_separatedScalarEnvelope u a θ)
      hf hg hη
  refine ⟨separatedPolynomialProfiles (retainedSeparatedPolynomial q r) u a θ, ?_⟩
  rw [separatedScalarSum_polynomial]
  exact hqr

theorem exists_retainedCompactSeparated_C1_approximation {a δ η : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hη : 0 < η) (R : ℝ)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) :
    ∃ as : List SeparatedScalarProfile, ∀ v : Fin 5 → ℝ,
      |separatedScalarSum as v -
          envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
            (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j) v| ≤ η ∧
        ‖fderiv ℝ (fun w => separatedScalarSum as w -
            envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
              (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j) w) v‖ ≤ η :=
  exists_compactSeparated_C1_approximation u α θ
    (contDiff_retainedNumeratorProfile ha R z) (contDiff_inversePowerExtension hδ _) hη

theorem exists_retainedCompactSeparated_C1_approximation_supported {a δ η : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hη : 0 < η) (R : ℝ)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) :
    ∃ as : List SeparatedScalarProfile,
      (∀ v : Fin 5 → ℝ, v 0 < -(u.radius : ℝ) →
        separatedScalarSum as v -
          envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
            (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j) v = 0) ∧
      ∀ v : Fin 5 → ℝ,
        |separatedScalarSum as v -
            envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
              (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j) v| ≤ η ∧
          ‖fderiv ℝ (fun w => separatedScalarSum as w -
              envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
                (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j) w) v‖ ≤ η := by
  obtain ⟨q, r, hqr⟩ := exists_envelopedRetainedScalarProduct_C1_approximation
    (contDiff_separatedScalarEnvelope u α θ) (hasCompactSupport_separatedScalarEnvelope u α θ)
      (contDiff_retainedNumeratorProfile ha R z) (contDiff_inversePowerExtension hδ _) hη
  refine ⟨separatedPolynomialProfiles (retainedSeparatedPolynomial q r) u α θ, ?_, ?_⟩
  · intro v hv
    rw [separatedScalarSum_polynomial]
    simp only [envelopedRetainedScalarProduct, separatedScalarEnvelope,
      u.zero_below _ hv, zero_mul, sub_self]
  · rw [separatedScalarSum_polynomial]
    exact hqr

end HighDimensionalNeumannPolya
