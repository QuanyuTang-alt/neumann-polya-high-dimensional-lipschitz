module

public import HighDimensionalNeumannPolya.DyadicAngularNearBound

/-!
The actual selected rectangles of momentum indices. Radial and angular
first stopping decisions are constant on the simultaneous fine momentum
cells and common parameter cell. Distinct stopping triples give disjoint
rectangles, and every pair with two nonzero, nonparallel endpoints is
covered by a selected rectangle.
-/

@[expose] public noncomputable section

open Set

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι]

theorem radialGridStopsAt_transport {c : ℝ} {n L : ℕ} (hnL : n ≤ L)
    {y a y' a' : EuclideanSpace ℝ ι} (hn : radialGridStopsAt c n y a)
    (hy : dyadicGridIndex c L y' = dyadicGridIndex c L y)
    (ha : dyadicGridIndex c L a' = dyadicGridIndex c L a) :
    radialGridStopsAt c n y' a' := by
  have he (l : ℕ) (hl : l ≤ n) :
      radialGridMomentumCenter c l y' a' = radialGridMomentumCenter c l y a := by
    unfold radialGridMomentumCenter ownDyadicGridCenter
    rw [dyadicGridIndex_eq_at_coarser (hl.trans hnL) hy,
      dyadicGridIndex_eq_at_coarser (hl.trans hnL) ha]
  exact ⟨by simpa only [he n le_rfl] using hn.1,
    fun l hl => by simpa only [he l hl.le] using hn.2 l hl⟩

theorem selectedGrid_decision_transport {c : ℝ} {n m k : ℕ}
    {y z a y' z' a' : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c n y a) (hm : radialGridStopsAt c m z a)
    (hk : pairGridStopsAt c n m k y z a)
    (hy : dyadicGridIndex c (n + k) y' = dyadicGridIndex c (n + k) y)
    (hz : dyadicGridIndex c (m + k) z' = dyadicGridIndex c (m + k) z)
    (ha : dyadicGridIndex c (max n m + k) a' = dyadicGridIndex c (max n m + k) a) :
    radialGridStopsAt c n y' a' ∧ radialGridStopsAt c m z' a' ∧
      pairGridStopsAt c n m k y' z' a' := by
  have ha₁ := dyadicGridIndex_eq_at_coarser (Nat.add_le_add_right (le_max_left n m) k) ha
  have ha₂ := dyadicGridIndex_eq_at_coarser (Nat.add_le_add_right (le_max_right n m) k) ha
  refine ⟨radialGridStopsAt_transport (Nat.le_add_right n k) hn hy ha₁,
    radialGridStopsAt_transport (Nat.le_add_right m k) hm hz ha₂, ?_⟩
  have he (l : ℕ) (hl : l ≤ k) :
      pairGridSeparation c n m l y' z' a' = pairGridSeparation c n m l y z a := by
    unfold pairGridSeparation refinedGridMomentumCenter ownDyadicGridCenter
    rw [dyadicGridIndex_eq_at_coarser (Nat.add_le_add_left hl n) hy,
      dyadicGridIndex_eq_at_coarser (Nat.add_le_add_left hl m) hz,
      dyadicGridIndex_eq_at_coarser (Nat.add_le_add_left hl (max n m)) ha]
  exact ⟨by simpa only [he k le_rfl] using hk.1,
    fun l hl => by simpa only [he l hl.le] using hk.2 l hl⟩

def selectedDyadicRectangle (c : ℝ) (n m k : ℕ)
    (y z : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  dyadicGridCell c (n + k) (dyadicGridIndex c (n + k) y) ×ˢ
    dyadicGridCell c (m + k) (dyadicGridIndex c (m + k) z)

theorem selectedDyadicRectangle_decision_const {c : ℝ} (hc : 0 < c)
    {n m k : ℕ} {y z a a' : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c n y a) (hm : radialGridStopsAt c m z a)
    (hk : pairGridStopsAt c n m k y z a)
    {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hp : p ∈ selectedDyadicRectangle c n m k y z)
    (ha : a' ∈ dyadicGridCell c (max n m + k) (dyadicGridIndex c (max n m + k) a)) :
    radialGridStopsAt c n p.1 a' ∧ radialGridStopsAt c m p.2 a' ∧
      pairGridStopsAt c n m k p.1 p.2 a' :=
  selectedGrid_decision_transport hn hm hk
    ((mem_dyadicGridCell_iff hc _ _ _).mp hp.1)
    ((mem_dyadicGridCell_iff hc _ _ _).mp hp.2)
    ((mem_dyadicGridCell_iff hc _ _ _).mp ha)

theorem selectedDyadicRectangles_disjoint_of_triple_ne {c : ℝ} (hc : 0 < c)
    {n m k n' m' k' : ℕ} {y z y' z' a : EuclideanSpace ℝ ι}
    (hn : radialGridStopsAt c n y a) (hm : radialGridStopsAt c m z a)
    (hk : pairGridStopsAt c n m k y z a)
    (hn' : radialGridStopsAt c n' y' a) (hm' : radialGridStopsAt c m' z' a)
    (hk' : pairGridStopsAt c n' m' k' y' z' a)
    (hne : (n, m, k) ≠ (n', m', k')) :
    Disjoint (selectedDyadicRectangle c n m k y z)
      (selectedDyadicRectangle c n' m' k' y' z') := by
  apply Set.disjoint_left.mpr
  intro p hp hp'
  have h := selectedDyadicRectangle_decision_const hc hn hm hk hp
    (mem_own_dyadicGridCell hc _ a)
  have h' := selectedDyadicRectangle_decision_const hc hn' hm' hk' hp'
    (mem_own_dyadicGridCell hc _ a)
  have hen := radialGridStopsAt_unique h.1 h'.1
  have hem := radialGridStopsAt_unique h.2.1 h'.2.1
  subst n'
  subst m'
  exact hne (by rw [pairGridStopsAt_unique h.2.2 h'.2.2])

theorem exists_selectedDyadicRectangle {c : ℝ} (hc : 0 < c)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1 / 20000)
    (y z a : EuclideanSpace ℝ ι) (hy : y + a ≠ 0) (hz : z + a ≠ 0)
    (hsep : 0 < projectiveDirectionSeparation (NormedSpace.normalize (y + a))
      (NormedSpace.normalize (z + a))) :
    ∃ n m k : ℕ, radialGridStopsAt c n y a ∧ radialGridStopsAt c m z a ∧
      pairGridStopsAt c n m k y z a ∧ (y, z) ∈ selectedDyadicRectangle c n m k y z := by
  let n := firstRadialGridLevel c y a
  let m := firstRadialGridLevel c z a
  have hn := firstRadialGridLevel_stops hc hsmall y a hy
  have hm := firstRadialGridLevel_stops hc hsmall z a hz
  let k := firstPairGridLevel c n m y z a
  exact ⟨n, m, k, hn, hm, firstPairGridLevel_stops hc hsmall hn hm hsep,
    mem_own_dyadicGridCell hc _ y, mem_own_dyadicGridCell hc _ z⟩

end HighDimensionalNeumannPolya
