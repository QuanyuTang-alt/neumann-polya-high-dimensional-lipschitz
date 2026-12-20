module

public import HighDimensionalNeumannPolya.RealFredholmExceptionalSet
public import Mathlib.Topology.Connected.Basic

/-!
A single accumulation point of invertible complex parameters excludes
the locally singular alternative along an entire connected real set.
The proof uses the finite-determinant local alternative, not an assumed
global analytic Fredholm theorem.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem connectedRealFredholm_frequently_unit
    {A : ℂ → H →L[ℂ] H} {S : Set ℝ} (hS : IsPreconnected S)
    (hA : ∀ s ∈ S, AnalyticAt ℂ A (s : ℂ))
    (htrace : ∀ s ∈ S, IsTraceClass (A (s : ℂ)))
    {s₀ : ℝ} (hs₀ : s₀ ∈ S)
    (hfreq₀ : ∃ᶠ w in 𝓝 (s₀ : ℂ), IsUnit (1 - A w)) :
    ∀ s ∈ S, ∃ᶠ w in 𝓝 (s : ℂ), IsUnit (1 - A w) := by
  let L : Set ℂ := interior {w | ¬IsUnit (1 - A w)}
  let B : Set ℝ := Complex.ofReal ⁻¹' L
  have hBopen : IsOpen B := isOpen_interior.preimage Complex.continuous_ofReal
  have hnotB (s : ℝ) :
      s ∉ B ↔ ∃ᶠ w in 𝓝 (s : ℂ), IsUnit (1 - A w) := by
    simp only [B, L, mem_preimage, mem_interior_iff_mem_nhds,
      ← eventually_mem_set, mem_ofPred_eq, not_eventually, not_not]
  have hunit (s : ℝ) (hs : IsUnit (1 - A (s : ℂ))) : s ∉ B := by
    intro hb
    exact (interior_subset hb) hs
  have hgood (s : ℝ) (hs : s ∈ S) (hsB : s ∉ B) : s ∈ interior Bᶜ := by
    have hc := localNuclearFredholm_eventually_unit (hA s hs) (htrace s hs)
      ((hnotB s).mp hsB)
    have hr := (tendsto_ofReal_punctured s).eventually hc
    apply mem_interior_iff_mem_nhds.mpr
    have hi := eventually_nhdsWithin_iff.mp hr
    filter_upwards [hi] with t ht
    by_cases hts : t = s
    · simpa only [hts, mem_compl_iff] using hsB
    · exact hunit t (ht (by simpa only [mem_compl_iff, mem_singleton_iff] using hts))
  have hcover : S ⊆ B ∪ interior Bᶜ := by
    intro s hs
    by_cases hb : s ∈ B
    · exact Or.inl hb
    · exact Or.inr (hgood s hs hb)
  have hdisj : Disjoint B (interior Bᶜ) :=
    disjoint_compl_right.mono_right interior_subset
  have hsub : S ⊆ interior Bᶜ := by
    rcases IsPreconnected.subset_or_subset hBopen isOpen_interior hdisj hcover hS
      with h | h
    · exact False.elim (((hnotB s₀).mpr hfreq₀) (h hs₀))
    · exact h
  intro s hs
  exact (hnotB s).mp (interior_subset (hsub hs))

theorem connectedRealFredholmExceptionalSet_countable
    {A : ℂ → H →L[ℂ] H} {S : Set ℝ} (hS : IsPreconnected S)
    (hA : ∀ s ∈ S, AnalyticAt ℂ A (s : ℂ))
    (htrace : ∀ s ∈ S, IsTraceClass (A (s : ℂ)))
    {s₀ : ℝ} (hs₀ : s₀ ∈ S)
    (hfreq₀ : ∃ᶠ w in 𝓝 (s₀ : ℂ), IsUnit (1 - A w)) :
    {s ∈ S | ¬IsUnit (1 - A (s : ℂ))}.Countable :=
  realFredholmExceptionalSet_countable hA htrace
    (connectedRealFredholm_frequently_unit hS hA htrace hs₀ hfreq₀)

end HighDimensionalNeumannPolya
