module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-!
A real function with zero local oscillation off a finite set changes
by at most the sum of the local oscillation bounds at that set.
The initial endpoint is regular; the final endpoint may be exceptional.
The induction passes each exceptional point once.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace HighDimensionalNeumannPolya

theorem eq_of_preconnected_zero_local_oscillation
    (g : ℝ → ℝ) (s : Set ℝ) (hs : IsPreconnected s)
    (hloc : ∀ t ∈ s, ∃ U ∈ 𝓝 t, ∀ u ∈ U, ∀ v ∈ U, |g u - g v| ≤ 0)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    g a = g b := by
  have he : ∀ t ∈ s, ∀ᶠ u in 𝓝 t, g u = g t := by
    intro t ht
    obtain ⟨U, hU, hosc⟩ := hloc t ht
    have htU : t ∈ U := mem_of_mem_nhds hU
    filter_upwards [hU] with u hu
    exact sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm (hosc u hu t htU) (abs_nonneg _)))
  let : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have hc : IsLocallyConstant (fun t : s => g t.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    exact (continuous_subtype_val : Continuous (fun t : s => t.val)).continuousAt
      (he t.val t.property)
  exact hc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

theorem finite_local_oscillation_sum
    (g κ : ℝ → ℝ) (S : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b →
      (∀ t ∈ S, t ∈ Ioc a b) →
      (∀ t ∈ Icc a b, ∃ U ∈ 𝓝 t, ∀ u ∈ U, ∀ v ∈ U, |g u - g v| ≤ κ t) →
      (∀ t ∈ Icc a b, t ∉ S → κ t = 0) →
      |g b - g a| ≤ ∑ t ∈ S, κ t := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a b hab hS hloc hzero
    by_cases hne : S.Nonempty
    · let r := S.min' hne
      have hrS : r ∈ S := S.min'_mem hne
      have hrmin : ∀ t ∈ S, r ≤ t := fun t ht => S.min'_le t ht
      have hra : a < r := (hS r hrS).1
      have hrb : r ≤ b := (hS r hrS).2
      obtain ⟨U, hU, hosc⟩ := hloc r ⟨hra.le, hrb⟩
      obtain ⟨l, hl, hlU⟩ := exists_Ioc_subset_of_mem_nhds' hU hra
      let u := (l + r) / 2
      have hlu : l < u := by dsimp [u]; linarith [hl.2]
      have hur : u < r := by dsimp [u]; linarith [hl.2]
      have hau : a ≤ u := hl.1.trans hlu.le
      have huU : u ∈ U := hlU ⟨hlu, hur.le⟩
      have hgua : g u = g a := by
        apply eq_of_preconnected_zero_local_oscillation g (Icc a u) isPreconnected_Icc
          ?_ ⟨hau, le_rfl⟩ ⟨le_rfl, hau⟩
        intro t ht
        have htab : t ∈ Icc a b := ⟨ht.1, ht.2.trans (hur.le.trans hrb)⟩
        have hnt : t ∉ S := by
          intro htS
          exact (hrmin t htS).not_gt (ht.2.trans_lt hur)
        simpa only [hzero t htab hnt] using hloc t htab
      by_cases hrend : r = b
      · have hsingleton : S = {r} := by
          ext t
          constructor
          · intro ht
            apply Finset.mem_singleton.mpr
            exact le_antisymm (by simpa only [← hrend] using (hS t ht).2) (hrmin t ht)
          · intro ht
            exact (Finset.mem_singleton.mp ht) ▸ hrS
        have hc := hosc r (mem_of_mem_nhds hU) u huU
        simpa only [hrend, hgua, hsingleton, Finset.sum_singleton] using hc
      · have hrblt : r < b := lt_of_le_of_ne hrb hrend
        have hfin : ∀ᶠ c in 𝓝 r, ∀ t ∈ S.erase r, c < t := by
          apply (Filter.eventually_all_finset (S.erase r)).mpr
          intro t ht
          exact Iio_mem_nhds (lt_of_le_of_ne (hrmin t (Finset.mem_of_mem_erase ht))
            (Finset.ne_of_mem_erase ht).symm)
        let V : Set ℝ := {c | c ∈ U ∧ c < b ∧ ∀ t ∈ S.erase r, c < t}
        have hUU : ∀ᶠ c in 𝓝 r, c ∈ U := hU
        have hB : ∀ᶠ c in 𝓝 r, c < b := Iio_mem_nhds hrblt
        have hV : V ∈ 𝓝 r := hUU.and (hB.and hfin)
        obtain ⟨k, hk, hkV⟩ := exists_Ico_subset_of_mem_nhds' hV hrblt
        let c := (r + k) / 2
        have hrc : r < c := by dsimp [c]; linarith [hk.1]
        have hck : c < k := by dsimp [c]; linarith [hk.1]
        have hcV : c ∈ V := hkV ⟨hrc.le, hck⟩
        have hac : a ≤ c := (hra.trans hrc).le
        have hrec : |g b - g c| ≤ ∑ t ∈ S.erase r, κ t := by
          apply ih (S.erase r) (Finset.erase_ssubset hrS) hcV.2.1.le
          · intro t ht
            exact ⟨hcV.2.2 t ht, (hS t (Finset.mem_of_mem_erase ht)).2⟩
          · intro t ht
            exact hloc t ⟨hac.trans ht.1, ht.2⟩
          · intro t ht hnt
            apply hzero t ⟨hac.trans ht.1, ht.2⟩
            intro htS
            exact hnt (Finset.mem_erase.mpr ⟨(hrc.trans_le ht.1).ne', htS⟩)
        have hcost : |g c - g a| ≤ κ r := by
          simpa only [hgua] using hosc c hcV.1 u huU
        calc
          |g b - g a| ≤ |g b - g c| + |g c - g a| := abs_sub_le _ _ _
          _ ≤ (∑ t ∈ S.erase r, κ t) + κ r := add_le_add hrec hcost
          _ = ∑ t ∈ S, κ t := Finset.sum_erase_add S κ hrS
    · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have he : g b = g a := by
        apply eq_of_preconnected_zero_local_oscillation g (Icc a b) isPreconnected_Icc
          ?_ ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
        intro t ht
        have hz := hzero t ht (by simp [hSempty])
        simpa only [hz] using hloc t ht
      simp only [he, sub_self, abs_zero, hSempty, Finset.sum_empty, le_refl]

end HighDimensionalNeumannPolya
