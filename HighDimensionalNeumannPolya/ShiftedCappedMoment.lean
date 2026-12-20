module

public import HighDimensionalNeumannPolya.ShiftedRootJet
public import HighDimensionalNeumannPolya.SharpMomentPrimitive

/-! The translated and rescaled test Φ of Section 15 with the chosen
smooth density. Its derivative vanishes on an explicit common interval. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

def shiftedMoment (q T l h : ℝ) := shiftedRootTest (momentPrimitive q T) l h

variable {q T l h y : ℝ}

theorem shiftedMoment_at_one (hq : 0 < q) (hT : q ≤ T) :
    shiftedMoment q T 1 0 = cappedMoment q T := by
  funext x
  rw [shiftedMoment, shiftedRootTest, div_one, sub_zero, momentPrimitive_sqrt hq hT]

theorem shiftedMoment_zero (hq : 0 < q) (hT : q ≤ T) (hl : 0 < l) (hh : 0 ≤ h)
    (hy : y < l*(q+h)^2) : shiftedMoment q T l h y = 0 := by
  apply momentPrimitive_zero hq hT
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity), div_lt_iff₀ hl, mul_comm]
  exact hy

theorem shiftedMoment_zero_nhds (hq : 0 < q) (hT : q ≤ T) (hl : 0 < l) (hh : 0 ≤ h) :
    ∀ᶠ y in 𝓝 0, shiftedMoment q T l h y = 0 :=
  (eventually_lt_nhds (by positivity : 0 < l*(q+h)^2)).mono
    (fun _ hy => shiftedMoment_zero hq hT hl hh hy)

theorem shiftedMoment_smooth (hq : 0 < q) (hT : q ≤ T) (hl : 0 < l) (hh : 0 ≤ h) :
    ContDiff ℝ ∞ (shiftedMoment q T l h) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : 0 < y
  · apply (momentPrimitive_smooth hq hT).contDiffAt.comp y
      (f := fun y => Real.sqrt (y/l) - h)
    exact ((Real.contDiffAt_sqrt (div_pos hy hl).ne').comp y
      (contDiffAt_id.div_const l)).sub contDiffAt_const
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    exact (eventually_lt_nhds ((not_lt.mp hy).trans_lt (by positivity : 0 < l*(q+h)^2))).mono
      (fun _ hx => shiftedMoment_zero hq hT hl hh hx)

theorem shiftedMoment_deriv_support (hq : 0 < q) (hT : q ≤ T) (hl : 0 < l) (hh : 0 ≤ h) :
    tsupport (deriv (shiftedMoment q T l h)) ⊆ Icc (l*(q+h)^2) (l*(2*T+h)^2) := by
  apply closure_minimal _ isClosed_Icc
  intro y hy
  have hlo : l*(q+h)^2 ≤ y := by
    by_contra! ht
    have hz : shiftedMoment q T l h =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds ht).mono (fun _ hx => shiftedMoment_zero hq hT hl hh hx)
    exact hy (by rw [hz.deriv_eq, deriv_const'])
  have hy₀ := lt_of_lt_of_le (by positivity : 0 < l*(q+h)^2) hlo
  have hd := ((hasDerivAt_id' y).div_const l).sqrt (div_pos hy₀ hl).ne'
  have he := (momentPrimitive_hasDerivAt hq hT _).comp y (hd.sub_const h)
  have ht : Real.sqrt (y/l) - h ∈ Function.support (momentDensity q T) := by
    intro hz
    exact hy (he.deriv.trans (by rw [hz, zero_mul]))
  refine ⟨hlo, ?_⟩
  have hu := (support_momentDensity hq hT ht).2
  rw [sub_le_iff_le_add, Real.sqrt_le_iff] at hu
  exact (div_le_iff₀ hl).mp hu.2 |>.trans_eq (mul_comm _ _)

theorem shiftedMoment_higher_support (hq : 0 < q) (hT : q ≤ T) (hl : 0 < l) (hh : 0 ≤ h)
    {k : ℕ} (hk : 1 ≤ k) :
    tsupport (iteratedDeriv k (shiftedMoment q T l h)) ⊆ Icc (l*(q+h)^2) (l*(2*T+h)^2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [iteratedDeriv_succ']
  exact (iteratedDeriv_tsupport_subset _ k).trans (shiftedMoment_deriv_support hq hT hl hh)

end HighDimensionalNeumannPolya
