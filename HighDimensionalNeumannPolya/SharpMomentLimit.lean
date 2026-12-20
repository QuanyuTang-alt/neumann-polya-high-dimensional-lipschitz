module

public import HighDimensionalNeumannPolya.SharpCappedGain

/-!
Sequential limit argument of Section 15. A diagonal selection is made
only after applying each bound at fixed parameters. In particular the
thresholds for the upper bound need not be uniform in either cutoff.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

namespace NormalizedDomain

theorem two_le_of_capped_bounds {X : ℕ → NormalizedDomain} {c : ℝ}
    (hd : Tendsto (fun n => (X n).d) atTop atTop)
    (htail : ∀ (s : ℕ → ℕ), Tendsto s atTop atTop →
      ∀ (q : ℕ → ℝ), (∀ n, 0 < q n) → Tendsto q atTop (𝓝 0) →
        Tendsto (fun n => (X (s n)).tail (q n) / (X (s n)).B) atTop (𝓝 0))
    (hupper : ∀ q T : ℝ, 0 < q → q ≤ 1 / 16 → 1 ≤ T → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (X n).relative (cappedMoment q T) / (X n).B ≤ 2 * c + ε) :
    2 ≤ 2 * c := by
  let T := fun n : ℕ => (n : ℝ) + 1
  let q := fun n : ℕ => (1 / 16 : ℝ) / T n
  have hT (n : ℕ) : 1 ≤ T n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hT₀ (n) : 0 < T n := zero_lt_one.trans_le (hT n)
  have hq (n : ℕ) : 0 < q n := div_pos (by norm_num) (hT₀ n)
  have hq' (n) : q n ≤ 1 / 16 := div_le_self (by norm_num) (hT n)
  have ht : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  have htq : Tendsto q atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hs (n : ℕ) : ∃ m ≥ n, 4 ≤ (X m).d ∧
      (X m).relative (cappedMoment (q n) (T n)) / (X m).B ≤ 2*c + 1 / T n :=
    ((eventually_ge_atTop n).and ((hd.eventually (eventually_ge_atTop 4)).and
      (hupper _ _ (hq n) (hq' n) (hT n) _ (one_div_pos.mpr (hT₀ n))))).exists
  choose s hsn hs using hs
  have hts : Tendsto s atTop atTop := tendsto_atTop_mono hsn tendsto_id
  have htv := tendsto_varianceFactor.comp (tendsto_p (Y := X ∘ s) (hd.comp hts))
  have htr := htail s hts (fun n => Real.sqrt (q n)) (fun n => Real.sqrt_pos.mpr (hq n))
    (by simpa only [Real.sqrt_zero] using htq.sqrt)
  have hl := (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (htq.const_mul 16)).mul htv).sub (htr.const_mul momentRemainderConstant)
  have hl' := hl.sub ((tendsto_const_nhds (x := sharpHighConstant)).div_atTop ht)
  have hu := (tendsto_const_nhds (x := 2*c)).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht)
  have hin := le_of_tendsto_of_tendsto hl' hu (Eventually.of_forall fun n =>
    ((X (s n)).normalized_capped_gain (hs n).1 (hq n) (hq' n) (hT n)).trans (hs n).2)
  simpa using hin

end NormalizedDomain

/-- Reduction to the small spectral tail and the integrated comparison.
Both estimates are needed only on sequences violating the stated bound. -/
theorem sharpGoal_of_moment_bounds
    (htail : ∀ X : ℕ → NormalizedDomain, Tendsto (fun n => (X n).d) atTop atTop →
      (∀ n, (X n).excess ≤ 1) → ∀ q : ℕ → ℝ, (∀ n, 0 < q n) → Tendsto q atTop (𝓝 0) →
        Tendsto (fun n => (X n).tail (q n) / (X n).B) atTop (𝓝 0))
    (hupper : ∀ (c : ℝ) (X : ℕ → NormalizedDomain), 0 < c → c < 1 →
      Tendsto (fun n => (X n).d) atTop atTop → (∀ n, (X n).excess < c) →
      ∀ q T : ℝ, 0 < q → q ≤ 1 / 16 → 1 ≤ T → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, (X n).relative (cappedMoment q T) / (X n).B ≤ 2 * c + ε) :
    SharpGoal := by
  rw [sharpGoal_iff_no_counterexample_sequence]
  rintro ⟨c, X, hc, hc1, hd, he⟩
  have h := NormalizedDomain.two_le_of_capped_bounds hd
    (fun s hs => htail (X ∘ s) (hd.comp hs) (fun n => ((he (s n)).trans hc1).le))
    (hupper c X hc hc1 hd he)
  linarith only [h, hc1]

end HighDimensionalNeumannPolya
