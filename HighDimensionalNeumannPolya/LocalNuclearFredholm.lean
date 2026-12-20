module

public import HighDimensionalNeumannPolya.FiniteRankDeterminant
public import HighDimensionalNeumannPolya.NuclearFiniteCoordinates
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
The local analytic Fredholm alternative for a nuclear family, proved
through finite rank-one sums and their local finite determinant.
Invertible points accumulating at the base exclude the identically
singular alternative.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem localNuclearFredholm_eventually_unit
    {A : ℂ → H →L[ℂ] H} {z : ℂ} (hA : AnalyticAt ℂ A z)
    (htrace : IsTraceClass (A z)) (hfreq : ∃ᶠ w in 𝓝 z, IsUnit (1 - A w)) :
    ∀ᶠ w in 𝓝[≠] z, IsUnit (1 - A w) := by
  obtain ⟨n, U, V, hsmall⟩ := htrace.exists_finite_coordinates
    (by norm_num : (0 : ℝ) < 1)
  have hR₀ : IsUnit (1 - (A z - U.comp V)) :=
    isUnit_one_sub_of_norm_lt_one hsmall
  have hc : ContinuousAt (fun w => 1 - (A w - U.comp V)) z :=
    continuousAt_const.sub (hA.continuousAt.sub continuousAt_const)
  have hR : ∀ᶠ w in 𝓝 z, IsUnit (1 - (A w - U.comp V)) :=
    hc (Units.isOpen.mem_nhds hR₀)
  have hdet := analyticAt_finiteRankLocalDeterminant hA U V hR₀
  have hfdet : ∃ᶠ w in 𝓝 z, finiteRankLocalDeterminant (A w) U V ≠ 0 :=
    (hfreq.and_eventually hR).mono fun w hw =>
      (finiteRankLocalDeterminant_ne_zero_iff (A w) U V hw.2).mpr hw.1
  have hn : ¬∀ᶠ w in 𝓝 z, finiteRankLocalDeterminant (A w) U V = 0 := by
    intro hz
    obtain ⟨w, hwne, hwzero⟩ := (hfdet.and_eventually hz).exists
    exact hwne hwzero
  have hi := hdet.eventually_eq_zero_or_eventually_ne_zero.resolve_left hn
  filter_upwards [hi, hR.filter_mono nhdsWithin_le_nhds] with w hw hRw
  exact (finiteRankLocalDeterminant_ne_zero_iff (A w) U V hRw).mp hw

end HighDimensionalNeumannPolya
