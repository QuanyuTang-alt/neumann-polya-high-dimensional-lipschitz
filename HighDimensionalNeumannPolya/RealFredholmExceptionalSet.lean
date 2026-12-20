module

public import HighDimensionalNeumannPolya.LocalNuclearFredholm
public import Mathlib.Topology.Order.Separable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
The singular real parameters of a locally analytic nuclear family are
countable, hence null, if invertible complex parameters accumulate at
each relevant real point.
-/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace HighDimensionalNeumannPolya

theorem tendsto_ofReal_punctured (s : ℝ) :
    Tendsto Complex.ofReal (𝓝[≠] s) (𝓝[≠] (s : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj] using ht

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem realFredholmExceptionalSet_countable
    {A : ℂ → H →L[ℂ] H} {S : Set ℝ}
    (hA : ∀ s ∈ S, AnalyticAt ℂ A (s : ℂ))
    (htrace : ∀ s ∈ S, IsTraceClass (A (s : ℂ)))
    (hfreq : ∀ s ∈ S, ∃ᶠ w in 𝓝 (s : ℂ), IsUnit (1 - A w)) :
    {s ∈ S | ¬IsUnit (1 - A (s : ℂ))}.Countable := by
  let B : Set ℝ := {s ∈ S | ¬IsUnit (1 - A (s : ℂ))}
  apply (countable_ofPred_isolated_within (s := B)).mono
  intro s hs
  refine ⟨hs, ?_⟩
  have hc := localNuclearFredholm_eventually_unit (hA s hs.1)
    (htrace s hs.1) (hfreq s hs.1)
  have hr := (tendsto_ofReal_punctured s).eventually hc
  have he : Bᶜ ∈ 𝓝[≠] s := hr.mono fun t ht => by
    simp only [B, mem_ofPred_eq]
    exact fun hb => hb.2 ht
  have hb : 𝓝[≠] s ⊓ 𝓟 B = ⊥ := inf_principal_eq_bot.mpr he
  simpa only [nhdsWithin, sdiff_eq_compl_inter, ← inf_principal,
    inf_assoc] using hb

theorem realFredholm_ae_unit
    {A : ℂ → H →L[ℂ] H} {S : Set ℝ}
    (hA : ∀ s ∈ S, AnalyticAt ℂ A (s : ℂ))
    (htrace : ∀ s ∈ S, IsTraceClass (A (s : ℂ)))
    (hfreq : ∀ s ∈ S, ∃ᶠ w in 𝓝 (s : ℂ), IsUnit (1 - A w)) :
    ∀ᵐ s : ℝ ∂volume, s ∈ S → IsUnit (1 - A (s : ℂ)) := by
  have hz := (realFredholmExceptionalSet_countable hA htrace hfreq).measure_zero volume
  simpa only [ae_iff, not_imp, not_not] using hz

end HighDimensionalNeumannPolya
