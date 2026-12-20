module

public import HighDimensionalNeumannPolya.DyadicSelectedRectangles

/-! The stopping rule evaluated at the centers or at any points in
the same three cells. -/

@[expose] public noncomputable section
open NormedSpace
namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι] {c L : ℝ} {n m k : ℕ}
    {y z a : EuclideanSpace ℝ ι}

structure GridSelection (c : ℝ) (n m k : ℕ) (y z a : EuclideanSpace ℝ ι) : Prop where
  fst : radialGridStopsAt c n y a
  snd : radialGridStopsAt c m z a
  pair : pairGridStopsAt c n m k y z a

omit [Fintype ι] in
theorem dyadicGridIndex_center (hc : 0 < c) (n : ℕ) (j : ι → ℤ) :
    dyadicGridIndex c n (dyadicGridCenter c n j) = j := by
  apply (mem_dyadicGridCell_iff hc n j _).mp
  have hw := dyadicGridWidth_pos hc n
  intro i
  change dyadicGridCenter c n j i - dyadicGridWidth c n / 2 ≤ dyadicGridCenter c n j i ∧
    dyadicGridCenter c n j i < dyadicGridCenter c n j i + dyadicGridWidth c n / 2
  constructor <;> linarith only [hw]

theorem GridSelection.transport (s : GridSelection c n m k y z a)
    {y' z' a' : EuclideanSpace ℝ ι}
    (hy : dyadicGridIndex c (n+k) y' = dyadicGridIndex c (n+k) y)
    (hz : dyadicGridIndex c (m+k) z' = dyadicGridIndex c (m+k) z)
    (ha : dyadicGridIndex c (max n m+k) a' = dyadicGridIndex c (max n m+k) a) :
    GridSelection c n m k y' z' a' := by
  obtain ⟨h₁, h₂, h₃⟩ := selectedGrid_decision_transport s.fst s.snd s.pair hy hz ha
  exact ⟨h₁,h₂,h₃⟩

theorem GridSelection.centers (s : GridSelection c n m k y z a) (hc : 0 < c) :
    GridSelection c n m k (ownDyadicGridCenter c (n+k) y) (ownDyadicGridCenter c (m+k) z)
      (ownDyadicGridCenter c (max n m+k) a) :=
  s.transport (dyadicGridIndex_center hc _ _) (dyadicGridIndex_center hc _ _)
    (dyadicGridIndex_center hc _ _)

theorem GridSelection.levels_unique (s : GridSelection c n m k y z a)
    {n' m' k' : ℕ} (s' : GridSelection c n' m' k' y z a) :
    n = n' ∧ m = m' ∧ k = k' := by
  have hn := radialGridStopsAt_unique s.fst s'.fst
  have hm := radialGridStopsAt_unique s.snd s'.snd
  subst n' m'
  exact ⟨rfl,rfl,pairGridStopsAt_unique s.pair s'.pair⟩

theorem GridSelection.near (s : GridSelection c n m k y z a) (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1/20000) :
    projectiveDirectionSeparation (normalize (y+a)) (normalize (z+a)) ≤ 4 * dyadicScale k :=
  pairGridStopsAt_actual_near hc hsmall s.fst s.snd s.pair (ownDyadicGridCenter_mem_full hc _ a)

theorem radial_upper_of_bound (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1/20000)
    (hL : 4 ≤ L) (h : radialGridStopsAt c n y a) (hb : ‖y+a‖ ≤ L) :
    ‖y+a‖ ≤ L * dyadicScale n := by
  cases n with
  | zero => simpa [dyadicScale] using hb
  | succ n =>
    exact (radialGridStopsAt_radial_upper_succ hc hsmall h).trans
      (mul_le_mul_of_nonneg_right hL (dyadicScale_pos _).le)

theorem GridSelection.radial_product (s : GridSelection c n m k y z a) (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1/20000) (hL : 4 ≤ L)
    (hy : ‖y+a‖ ≤ L) (hz : ‖z+a‖ ≤ L) :
    ‖y+a‖ * ‖z+a‖ ≤ L^2 * dyadicScale (max n m) := by
  have hL' : 0 ≤ L := by linarith
  rcases le_total n m with h|h
  · rw [max_eq_right h, sq, mul_assoc]
    exact mul_le_mul hy (radial_upper_of_bound hc hsmall hL s.snd hz) (norm_nonneg _) hL'
  rw [max_eq_left h, sq, mul_assoc, mul_comm ‖y+a‖]
  exact mul_le_mul hz (radial_upper_of_bound hc hsmall hL s.fst hy) (norm_nonneg _) hL'

end HighDimensionalNeumannPolya
