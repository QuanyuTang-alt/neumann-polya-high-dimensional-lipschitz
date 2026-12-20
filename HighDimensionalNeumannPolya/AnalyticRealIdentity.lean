module

public import HighDimensionalNeumannPolya.RealFredholmExceptionalSet

/-!
An analytic complex curve that vanishes on nearby real parameters
vanishes on a complex neighborhood. In particular real idempotence
of an analytic operator curve propagates to a complex neighborhood.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem analyticAt_eventually_zero_of_real
    {f : ℂ → E} {s : ℝ} (hf : AnalyticAt ℂ f (s : ℂ))
    (hr : ∀ᶠ t : ℝ in 𝓝 s, f (t : ℂ) = 0) :
    ∀ᶠ z in 𝓝 (s : ℂ), f z = 0 := by
  apply hf.frequently_zero_iff_eventually_zero.mp
  by_contra h
  have hc : ∀ᶠ z in 𝓝[≠] (s : ℂ), f z ≠ 0 := not_frequently.mp h
  have hn := (tendsto_ofReal_punctured s).eventually hc
  have hz : ∀ᶠ t : ℝ in 𝓝[≠] s, f (t : ℂ) = 0 :=
    hr.filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[≠] s, False := hn.and hz |>.mono fun _ ht => ht.1 ht.2
  obtain ⟨_, hfalse⟩ := he.exists
  exact hfalse

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

theorem analyticAt_eventually_idempotent_of_real
    {P : ℂ → B} {s : ℝ} (hP : AnalyticAt ℂ P (s : ℂ))
    (hr : ∀ᶠ t : ℝ in 𝓝 s, P (t : ℂ) * P (t : ℂ) = P (t : ℂ)) :
    ∀ᶠ z in 𝓝 (s : ℂ), P z * P z = P z := by
  have hz := analyticAt_eventually_zero_of_real ((hP.mul hP).sub hP)
    (hr.mono fun _ ht => sub_eq_zero.mpr ht)
  exact hz.mono fun _ ht => sub_eq_zero.mp ht

end HighDimensionalNeumannPolya
